import AxlerZhengPaper.Analysis.ToeplitzLocalization
import AxlerZhengPaper.Analysis.DecayEstimateProof
import Mathlib.Algebra.Star.Subalgebra

/-! # Lemma B: the localized operators form a unital *-subalgebra

The class `𝒜_ρ` of Main Axler Zheng.tex:224-231 is `schurAlgebra hQ hρ`: bounded operators
whose weighted kernel `B_S` has finite Schur norm and Schur tails outside `E_R` tending to
zero. It is a unital `*`-subalgebra of `𝓑(H)` and contains `T_alg`.

The bundled `StarSubalgebra` needs the `*`-structure of `H →L[ℂ] H`, hence a
`CompleteSpace (H Q)` instance; `bergmanComplete` supplies one from `W₀`.
-/

noncomputable section
open MeasureTheory Function ContinuousLinearMap
open scoped ENNReal ComplexConjugate

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ} {ρ : D → ℝ}

/-- PAPER: Main Axler Zheng.tex:32
Under `W₀` the Bergman space is complete and the kernel reproduces holomorphic
representatives on the disk. -/
theorem bergmanComplete (hQ : W₀ Q) : CompleteSpace (H Q) ∧ kernelReproducesOnDisk Q := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ScaleFor Q ρ := hQ.2.2
  obtain ⟨C, _, hb⟩ := bergmanPointwiseBound hQ ρ hρ
  have hc : Continuous (fun z : D => C / ρ z / Real.exp (-Q z.val)) :=
    (continuous_const.div (scaleContinuous hρ.2.1) (fun z => (hρ.1 z).ne')).div
      (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg)
      (fun z => (Real.exp_pos _).ne')
  exact ⟨bergmanCompleteOfLocalBound hb hc, bergmanKernelSpec hb hc⟩

/-- PAPER: Main Axler Zheng.tex:330
Conjugate transposition preserves Schur bounds: rows and columns trade places. -/
theorem SchurBound.conjTranspose {F : D → D → ℂ} {a : ℝ} (h : SchurBound F a) :
    SchurBound (fun z w => conj (F w z)) a := by
  simp only [SchurBound, RCLike.enorm_conj]
  exact ⟨h.2, h.1⟩

/-- PAPER: Main Axler Zheng.tex:330
`E_R` is symmetric, so conjugate transposition preserves small Schur tails. -/
theorem schurTailSmall.conjTranspose {F : D → D → ℂ} (h : schurTailSmall ρ F) :
    schurTailSmall ρ (fun z w => conj (F w z)) := by
  intro ε hε
  obtain ⟨R, hR, hb⟩ := h ε hε
  refine ⟨R, hR, ?_⟩
  convert hb.conjTranspose using 1
  funext z w
  by_cases hn : nearScale ρ R z w
  · simp [hn, nearScale_symm hn]
  · have hn' : ¬ nearScale ρ R w z := fun h' => hn (nearScale_symm h')
    simp [hn, hn']

/-- PAPER: Main Axler Zheng.tex:330
`B_{S*}(z, η) = conj (B_S(η, z))`. -/
theorem weightedOpKernel_adjoint [CompleteSpace (H Q)] (S : H Q →L[ℂ] H Q) (z w : D) :
    weightedOpKernel Q (adjoint S) z w = conj (weightedOpKernel Q S w z) := by
  simp only [weightedOpKernel, adjoint_inner_right, Complex.real_smul, map_mul,
    Complex.conj_ofReal, inner_conj_symm]
  ring_nf

/-- PAPER: Main Axler Zheng.tex:330 -/
theorem weightedOpKernel_smul (c : ℂ) (S : H Q →L[ℂ] H Q) (z w : D) :
    weightedOpKernel Q (c • S) z w = c * weightedOpKernel Q S z w := by
  unfold weightedOpKernel
  rw [show (c • S) (K Q w) = c • S (K Q w) from rfl]
  erw [inner_smul_right (𝕜 := ℂ) (K Q z) (S (K Q w)) c]
  rw [mul_smul_comm]

/-- PAPER: Main Axler Zheng.tex:330 -/
theorem weightedOpKernel_add (S T : H Q →L[ℂ] H Q) (z w : D) :
    weightedOpKernel Q (S + T) z w = weightedOpKernel Q S z w + weightedOpKernel Q T z w := by
  simp [weightedOpKernel, inner_add_right, smul_add]

/-- PAPER: Main Axler Zheng.tex:224-231 (Lemma B), 255, 297, 315-331
**Lemma B.** The class `𝒜_ρ` of operators whose weighted kernel is Schur-localized at
scale `ρ`, as a unital `*`-subalgebra of `𝓑(H)`. Membership also records measurability
of `B_S`, which holds for every bounded operator (`mem_schurAlgebra_iff`). -/
def schurAlgebra [CompleteSpace (H Q)] (hQ : W₀ Q) (hρ : ScaleFor Q ρ) :
    StarSubalgebra ℂ (H Q →L[ℂ] H Q) where
  carrier := {S | schurLocalized ρ (weightedOpKernel Q S)}
  mul_mem' {S T} hS hT := by
    have hk := (bergmanComplete hQ).2
    change schurLocalized ρ (weightedOpKernel Q (S * T))
    rw [weightedKernel_mul hQ hk]
    refine hS.product hρ.2.1 hρ.1 hT fun z w => ?_
    simpa only [one_mul] using kernelPairIntegrable hQ hk S T z w
      (p := fun _ => 1) (c := 1) measurable_const (fun _ => by simp)
  add_mem' {S T} hS hT := by
    change schurLocalized ρ (weightedOpKernel Q (S + T))
    have he : weightedOpKernel Q (S + T) =
        fun z w => weightedOpKernel Q S z w + weightedOpKernel Q T z w :=
      funext fun z => funext fun w => weightedOpKernel_add S T z w
    rw [he]
    exact hS.plus hρ.2.1 hρ.1 hT
  algebraMap_mem' c := by
    have hk := (bergmanComplete hQ).2
    rw [Algebra.algebraMap_eq_smul_one]
    change schurLocalized ρ (weightedOpKernel Q (c • (1 : H Q →L[ℂ] H Q)))
    have he : weightedOpKernel Q (c • (1 : H Q →L[ℂ] H Q)) =
        fun z w => (fun _ : D => c) z * weightedOpKernel Q 1 z w :=
      funext fun z => funext fun w => weightedOpKernel_smul c 1 z w
    rw [he]
    exact (projectionLocalized hQ hρ hk (decayEstimateProof hQ hρ)
      (integralEstimateProof hQ hρ)).left_mul measurable_const
      (by positivity : (0 : ℝ) < ‖c‖ + 1) (fun _ => by linarith)
  star_mem' {S} hS := by
    have hk := (bergmanComplete hQ).2
    change schurLocalized ρ (weightedOpKernel Q (star S))
    have he : weightedOpKernel Q (star S) = fun z w => conj (weightedOpKernel Q S w z) :=
      funext fun z => funext fun w => by rw [star_eq_adjoint, weightedOpKernel_adjoint]
    refine ⟨weightedKernelMeasurable hQ hk _, ?_, ?_⟩
    · obtain ⟨a, ha, hb⟩ := hS.2.1
      exact ⟨a, ha, he ▸ hb.conjTranspose⟩
    · exact he ▸ hS.2.2.conjTranspose

/-- PAPER: Main Axler Zheng.tex:224-229
Membership in `𝒜_ρ` is exactly `‖B_S‖_Sch < ∞` and `‖B_S 1_{E_R^c}‖_Sch → 0`. -/
theorem mem_schurAlgebra_iff [CompleteSpace (H Q)] (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    (S : H Q →L[ℂ] H Q) :
    S ∈ schurAlgebra hQ hρ ↔
      (∃ a : ℝ, 0 < a ∧ SchurBound (weightedOpKernel Q S) a) ∧
        schurTailSmall ρ (weightedOpKernel Q S) :=
  ⟨fun h => ⟨h.2.1, h.2.2⟩,
   fun h => ⟨weightedKernelMeasurable hQ (bergmanComplete hQ).2 S, h.1, h.2⟩⟩

/-- PAPER: Main Axler Zheng.tex:224-231,297,330 (Lemma B, containment)
`𝒜_ρ` contains every finite sum of finite products of bounded-symbol Toeplitz operators. -/
theorem tAlg_mem_schurAlgebra [CompleteSpace (H Q)] (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    {S : H Q →L[ℂ] H Q} (hS : T_alg Q S) : S ∈ schurAlgebra hQ hρ :=
  localizedOfTAlg hQ ρ hρ (decayEstimateProof hQ hρ) (integralEstimateProof hQ hρ) S hS

end AxlerZhengPaper.Analysis
