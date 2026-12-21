import AxlerZhengPaper.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integration by parts for ∂/∂z̄

For `f` of class `C¹` on an open set `Ω ⊆ ℂ` and `g` of class `C¹` with compact support in `Ω`,
`∫ (∂f/∂z̄) g = −∫ f (∂g/∂z̄)` against Lebesgue measure. Derived from Mathlib's integration by
parts for Fréchet derivatives in the directions `1` and `I`.
-/

open MeasureTheory Set Filter

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂f/∂z` vanishes off the closed support of `f`. -/
theorem dz_eq_zero_of_notMem_tsupport {f : ℂ → E} {z : ℂ} (hz : z ∉ tsupport f) : dz f z = 0 := by
  have : fderiv ℝ f z = 0 := by
    by_contra h; exact hz (support_fderiv_subset ℝ h)
  simp [dz, this]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂f/∂z̄` vanishes off the closed support of `f`. -/
theorem dzbar_eq_zero_of_notMem_tsupport {f : ℂ → E} {z : ℂ} (hz : z ∉ tsupport f) :
    dzbar f z = 0 := by
  have : fderiv ℝ f z = 0 := by
    by_contra h; exact hz (support_fderiv_subset ℝ h)
  simp [dzbar, this]

end Complex

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
A function smooth on an open set containing its closed support is smooth everywhere. -/
theorem ContDiffOn.contDiff_of_tsupport_subset {𝕜 F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : WithTop ℕ∞} {g : F → G} {Ω : Set F} (hg : ContDiffOn 𝕜 n g Ω) (hΩ : IsOpen Ω)
    (hgΩ : tsupport g ⊆ Ω) : ContDiff 𝕜 n g := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ Ω
  · exact hg.contDiffAt (hΩ.mem_nhds hx)
  · have h0 : g =ᶠ[nhds x] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hgΩ h)
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
A function continuous on `Ω` and zero off a compact `K ⊆ Ω` is integrable. -/
theorem MeasureTheory.integrable_of_continuousOn_of_eq_zero {X F : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup F] {Ω K : Set X} {h : X → F}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hc : ContinuousOn h Ω) (hz : ∀ x ∉ K, h x = 0) :
    Integrable h μ :=
  ((hc.mono hKΩ).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero hz

namespace Complex

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Integration by parts for `∂/∂z̄`: `∫ (∂f/∂z̄) g = −∫ f (∂g/∂z̄)`. -/
theorem integral_dzbar_mul {Ω : Set ℂ} (hΩ : IsOpen Ω) {f g : ℂ → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω) (hgc : HasCompactSupport g)
    (hgΩ : tsupport g ⊆ Ω) :
    ∫ z, dzbar f z * g z = -∫ z, f z * dzbar g z := by
  have hg' : ContDiff ℝ 1 g := hg.contDiff_of_tsupport_subset hΩ hgΩ
  have hfc : ContinuousOn f Ω := hf.continuousOn
  have hf'c : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hg'c : Continuous (fderiv ℝ g) := hg'.continuous_fderiv one_ne_zero
  have hfd : ∀ x ∈ tsupport g, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn one_ne_zero x (hgΩ hx)).differentiableAt (hΩ.mem_nhds (hgΩ hx))
  have hgd : ∀ x ∈ tsupport f, DifferentiableAt ℝ g x := fun x _ =>
    hg'.differentiable one_ne_zero x
  have hgz : ∀ x ∉ tsupport g, g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hg'z : ∀ x ∉ tsupport g, fderiv ℝ g x = 0 := fun x hx => by
    by_contra h; exact hx (support_fderiv_subset ℝ h)
  have ibp : ∀ v : ℂ, ∫ z, f z * fderiv ℝ g z v = -∫ z, fderiv ℝ f z v * g z := fun v => by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ hfd hgd
    · exact integrable_of_continuousOn_of_eq_zero hgc hgΩ
        ((hf'c.clm_apply continuousOn_const).mul hg'.continuous.continuousOn)
        fun x hx => by simp [hgz x hx]
    · exact integrable_of_continuousOn_of_eq_zero hgc hgΩ
        (hfc.mul (hg'c.clm_apply continuous_const).continuousOn)
        fun x hx => by simp [hg'z x hx]
    · exact integrable_of_continuousOn_of_eq_zero hgc hgΩ
        (hfc.mul hg'.continuous.continuousOn) fun x hx => by simp [hgz x hx]
  have i1 : ∀ v : ℂ, Integrable (fun z => f z * fderiv ℝ g z v) := fun v =>
    integrable_of_continuousOn_of_eq_zero hgc hgΩ
      (hfc.mul (hg'c.clm_apply continuous_const).continuousOn) fun x hx => by simp [hg'z x hx]
  have i2 : ∀ v : ℂ, Integrable (fun z => fderiv ℝ f z v * g z) := fun v =>
    integrable_of_continuousOn_of_eq_zero hgc hgΩ
      ((hf'c.clm_apply continuousOn_const).mul hg'.continuous.continuousOn)
      fun x hx => by simp [hgz x hx]
  have e1 : (fun z => dzbar f z * g z) =
      fun z => (1 / 2 : ℂ) * (fderiv ℝ f z 1 * g z) + (I / 2) * (fderiv ℝ f z I * g z) := by
    funext z; simp only [dzbar, smul_eq_mul]; ring
  have e2 : (fun z => f z * dzbar g z) =
      fun z => (1 / 2 : ℂ) * (f z * fderiv ℝ g z 1) + (I / 2) * (f z * fderiv ℝ g z I) := by
    funext z; simp only [dzbar, smul_eq_mul]; ring
  rw [e1, e2, integral_add ((i2 1).const_mul _) ((i2 I).const_mul _),
    integral_add ((i1 1).const_mul _) ((i1 I).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, ibp 1, ibp I]
  ring

end Complex
