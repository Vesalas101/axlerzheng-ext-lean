import AxlerZhengPaper.Analysis.KernelLocalTools
import AxlerZhengPaper.Analysis.DistanceWeightedDbar
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Cutoff times holomorphic function

For a smooth real cutoff `χ` with `tsupport χ` inside a compact `T ⊆ U ⊆ 𝔻` and `k` holomorphic
on the open set `U`, the product `F = χ k` (zero off `T`) is `C¹` on `𝔻`, solves `∂̄F = F_z̄`
weakly there, and `|F_z̄| ≤ |Dχ| |k|` on `𝔻`, with `F_z̄ = 0` off `T` (`cutoffMul_props`). The
datum `F_z̄/√λ` is square integrable for the weight `e^{−2Q}` (`integrableOn_dzbar_cutoffMul`).

These are the functions `χ K_b` (in the proof of the decay estimate (7)) and `χ e^h` (in the
peak construction for the lower half of (6)).
-/

noncomputable section
open MeasureTheory Metric Complex Set Laplacian
open scoped ContDiff Topology

namespace AxlerZhengPaper.Analysis

/-- The product of a real cutoff and a complex function. -/
def cutoffMul (χ : ℂ → ℝ) (k : ℂ → ℂ) (z : ℂ) : ℂ := (χ z : ℂ) * k z

theorem norm_dzbar_ofReal_le {χ : ℂ → ℝ} {z : ℂ} (hχ : DifferentiableAt ℝ χ z) :
    ‖dzbar (fun w => (χ w : ℂ)) z‖ ≤ ‖fderiv ℝ χ z‖ := by
  refine (norm_dzbar_le _ _).trans ?_
  have h : HasFDerivAt (fun w => (χ w : ℂ)) (ofRealCLM.comp (fderiv ℝ χ z)) z :=
    ofRealCLM.hasFDerivAt.comp z hχ.hasFDerivAt
  rw [h.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ofRealCLM_norm, one_mul]

/-- PAPER: Main Axler Zheng.tex:81-100 (`F = χ K_b` and `F = χ e^h`)
**Cutoff products.** -/
theorem cutoffMul_props {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ D) {k : ℂ → ℂ}
    (hk : DifferentiableOn ℂ k U) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {T : Set ℂ}
    (hT : IsCompact T) (hTU : T ⊆ U) (hχT : tsupport χ ⊆ T) :
    ContDiffOn ℝ 1 (cutoffMul χ k) D ∧ HasWeakDbar D (cutoffMul χ k) (dzbar (cutoffMul χ k)) ∧
      (∀ z ∈ D, ‖dzbar (cutoffMul χ k) z‖ ≤ ‖fderiv ℝ χ z‖ * ‖k z‖) ∧
      (∀ z, z ∉ T → dzbar (cutoffMul χ k) z = 0) ∧ (∀ z, z ∉ T → cutoffMul χ k z = 0) ∧
      ContinuousOn (dzbar (cutoffMul χ k)) D := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hχc : ContDiff ℝ 1 (fun w => (χ w : ℂ)) := ofRealCLM.contDiff.comp hχ1
  have hkU : ContDiffOn ℝ 1 k U :=
    ((hk.contDiffOn hU (n := 1)).restrict_scalars ℝ)
  have hzero : ∀ z, z ∉ T → cutoffMul χ k z = 0 := fun z hz => by
    have : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hχT h))
    simp [cutoffMul, this]
  have hsuppF : tsupport (cutoffMul χ k) ⊆ T := by
    refine closure_minimal (fun z hz => ?_) hT.isClosed
    by_contra h; exact hz (hzero z h)
  have hdz0 : ∀ z, z ∉ T → dzbar (cutoffMul χ k) z = 0 := fun z hz =>
    dzbar_eq_zero_of_notMem_tsupport (fun h => hz (hsuppF h))
  have hCD : ContDiffOn ℝ 1 (cutoffMul χ k) D := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hxU : x ∈ U
    · exact ⟨U, hU, hxU, (hχc.contDiffOn.mul hkU).mono inter_subset_right⟩
    · refine ⟨Tᶜ, hT.isClosed.isOpen_compl, fun h => hxU (hTU h), ?_⟩
      exact (contDiffOn_const (c := (0 : ℂ))).congr fun z hz => hzero z hz.2
  refine ⟨hCD, hasWeakDbar_of_contDiffOn isOpen_D hCD, fun z hz => ?_, hdz0, hzero, ?_⟩
  · by_cases hzU : z ∈ U
    · have hkz : DifferentiableAt ℂ k z := hk.differentiableAt (hU.mem_nhds hzU)
      have hχz : DifferentiableAt ℝ χ z := hχ1.differentiable one_ne_zero z
      have hm := dzbar_mul (f := fun w => (χ w : ℂ)) (g := k)
        ((hχc.differentiable one_ne_zero) z) (hkz.restrictScalars ℝ)
      rw [show cutoffMul χ k = fun w => (χ w : ℂ) * k w from rfl, hm,
        dzbar_eq_zero_of_differentiableAt hkz, mul_zero, add_zero, norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_dzbar_ofReal_le hχz) (norm_nonneg _)
    · rw [hdz0 z (fun h => hzU (hTU h)), norm_zero]; positivity
  · have := ContDiffOn.dzbar (n := 0) (by simpa using hCD) isOpen_D
    exact this.continuousOn

/-- PAPER: Main Axler Zheng.tex:81-100 (`‖g/√λ‖ < ∞`)
The datum of a cutoff product is square integrable against `e^{−2Q}/λ`, `λ = Δ(2Q)/4`. -/
theorem integrableOn_dzbar_cutoffMul {Q : ℂ → ℝ} (hQ : W₀ Q) {U : Set ℂ} (hU : IsOpen U)
    (hUD : U ⊆ D) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k U) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {T : Set ℂ} (hT : IsCompact T) (hTU : T ⊆ U) (hχT : tsupport χ ⊆ T)
    {θ : ℂ → ℝ} (hθ : ContinuousOn θ D) :
    IntegrableOn (fun z => ‖dzbar (cutoffMul χ k) z‖ ^ 2 / (Δ (fun w => 2 * Q w) z / 4) *
      Real.exp (θ z)) D := by
  obtain ⟨-, -, -, hdz0, -, hcont⟩ := cutoffMul_props hU hUD hk hχ hT hTU hχT
  have hΦ : ContDiffOn ℝ 2 (fun w => 2 * Q w) D := contDiffOn_const.mul hQ.1
  have hlam : ∀ z ∈ D, Δ (fun w => 2 * Q w) z / 4 ≠ 0 := fun z hz => by
    rw [laplacian_two_mul hQ.1 hz]; have := hQ.2.1 z hz; positivity
  have hfc : ContinuousOn (fun z => ‖dzbar (cutoffMul χ k) z‖ ^ 2 /
      (Δ (fun w => 2 * Q w) z / 4) * Real.exp (θ z)) D :=
    ((hcont.norm.pow 2).div (continuousOn_laplacian_div_four isOpen_D hΦ) hlam).mul
      (Real.continuous_exp.comp_continuousOn hθ)
  have hTD : T ⊆ D := hTU.trans hUD
  refine IntegrableOn.of_forall_sdiff_eq_zero ((hfc.mono hTD).integrableOn_compact hT)
    isOpen_D.measurableSet fun z hz => ?_
  simp [hdz0 z hz.2]

end AxlerZhengPaper.Analysis
