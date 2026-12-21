import AxlerZhengPaper.Analysis.ProjectionKernelTail
import AxlerZhengPaper.Analysis.SchurLocalization
import AxlerZhengPaper.Analysis.ToeplitzKernelProduct

/-! # Lemma B for finite sums of finite Toeplitz products -/

noncomputable section
open MeasureTheory Function
open scoped ENNReal Classical

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ} {ρ : D → ℝ}

/-- PAPER: Main Axler Zheng.tex:87-91,115-118,232-254
The integral input bounds rows, hence also columns by symmetry.
Fourth-order decay supplies arbitrarily small Schur tails. -/
theorem projectionLocalized [CompleteSpace (H Q)] (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    (hk : kernelReproducesOnDisk Q) (hdecay : DecayEstimate Q ρ) (hint : IntegralEstimate Q) :
    schurLocalized ρ (weightedOpKernel Q 1) := by
  obtain ⟨a, ha, h⟩ := hint
  refine ⟨weightedKernelMeasurable hQ hk _, ⟨a, ha, h, fun w => ?_⟩, ?_⟩
  · refine le_trans (lintegral_mono (g := fun z => ‖weightedOpKernel Q 1 w z‖ₑ) ?_) (h w)
    intro z
    simp only [← ofReal_norm, weightedOpKernel, one_apply_eq_self, norm_smul,
      mul_comm (Real.exp (-Q z.val)), norm_inner_symm (𝕜 := ℂ) (K Q z), le_refl]
  · intro ε hε
    obtain ⟨C, hC, ht⟩ := projectionKernelTail hρ hdecay
    let R := max 1 (C / ε)
    have hR : 1 ≤ R := le_max_left _ _
    have hr := zero_lt_one.trans_le hR
    refine ⟨R, hr, (ht R hR).weaken ?_⟩
    rw [div_le_iff₀ hr, mul_comm]
    exact (div_le_iff₀ hε).mp (le_max_right _ _)

/-- PAPER: Main Axler Zheng.tex:266-300
Sandwich a bounded symbol between two copies of the localized projection. -/
theorem toeplitzLocalized [CompleteSpace (H Q)] (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    (hk : kernelReproducesOnDisk Q) (hB : schurLocalized ρ (weightedOpKernel Q 1))
    (φ : Lp ℂ ∞ dA) : schurLocalized ρ (weightedOpKernel Q (T Q φ)) := by
  obtain ⟨p, hp, hb, he⟩ := boundedSymbolRep φ
  have hm : Measurable (fun x : D => p x.val) := hp.comp measurable_subtype_coe
  have hc : 0 < ‖φ‖ + 1 := by positivity
  have hbd (x : D) : ‖p x.val‖ ≤ ‖φ‖ + 1 := (hb _).trans (by linarith)
  rw [weightedKernel_toeplitz hQ hk φ he]
  exact hB.product hρ.2.1 hρ.1 (hB.left_mul hm hc hbd)
    (fun z w => kernelPairIntegrable hQ hk 1 1 z w hm hbd)

/-- PAPER: Main Axler Zheng.tex:224-231,301-331
Lemma B up to containment of the algebraic Toeplitz algebra.
The empty word is the identity and the empty sum is the zero operator. -/
theorem localizedOfTAlg {Q : ℂ → ℝ} (hQ : W₀ Q) (ρ : D → ℝ) (hρ : ScaleFor Q ρ)
    (hdecay : DecayEstimate Q ρ) (hint : IntegralEstimate Q)
    (S : H Q →L[ℂ] H Q) (hS : T_alg Q S) :
    schurLocalized ρ (weightedOpKernel Q S) := by
  obtain ⟨C, _, hb⟩ := bergmanPointwiseBound hQ ρ hρ
  have hc : Continuous (fun z : D => C / ρ z / Real.exp (-Q z.val)) :=
    (continuous_const.div (scaleContinuous hρ.2.1) (fun z => (hρ.1 z).ne')).div
      (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg)
      (fun z => (Real.exp_pos _).ne')
  let _ : CompleteSpace (H Q) := bergmanCompleteOfLocalBound hb hc
  have hk := bergmanKernelSpec hb hc
  have hB := projectionLocalized hQ hρ hk hdecay hint
  have word (l : List (Lp ℂ ∞ dA)) :
      schurLocalized ρ (weightedOpKernel Q (l.map (T Q)).prod) := by
    induction l with
    | nil => exact hB
    | cons φ l ih =>
      simp only [List.map_cons, List.prod_cons, weightedKernel_mul hQ hk]
      refine (toeplitzLocalized hQ hρ hk hB φ).product hρ.2.1 hρ.1 ih ?_
      intro z w
      simpa only [one_mul] using kernelPairIntegrable hQ hk (T Q φ) (l.map (T Q)).prod
        z w (p := fun _ => 1) (c := 1) measurable_const (fun _ => by simp)
  obtain ⟨words, rfl⟩ := hS
  induction words with
  | nil =>
    have he : weightedOpKernel Q 0 = fun _ _ => 0 := by
      funext z w
      simp [weightedOpKernel]
    simp only [List.map_nil, List.sum_nil, he]
    refine ⟨measurable_const, ⟨1, zero_lt_one, ?_⟩, fun ε _ => ⟨1, zero_lt_one, ?_⟩⟩ <;>
      simp [SchurBound]
  | cons l ls ih =>
    have he (A B : H Q →L[ℂ] H Q) :
        weightedOpKernel Q (A + B) =
          fun z w => weightedOpKernel Q A z w + weightedOpKernel Q B z w := by
      funext z w
      simp [weightedOpKernel, inner_add_right, smul_add]
    rw [List.map_cons, List.sum_cons, he]
    exact (word l).plus hρ.2.1 hρ.1 ih

/-- PAPER: Main Axler Zheng.tex:224-231,424
The exact localization input to the conditional sufficiency theorem. -/
theorem schurTailOfTAlgOfEstimates (hQ : W₀ Q) (ρ : D → ℝ) (hρ : ScaleFor Q ρ)
    (S : H Q →L[ℂ] H Q) (hdecay : DecayEstimate Q ρ) (hint : IntegralEstimate Q)
    (hS : T_alg Q S) : schurTailSmall ρ (weightedOpKernel Q S) :=
  (localizedOfTAlg hQ ρ hρ hdecay hint S hS).2.2

end AxlerZhengPaper.Analysis
