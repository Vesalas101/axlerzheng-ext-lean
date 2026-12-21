import AxlerZhengPaper.Analysis.DbarBergmanProjection
import AxlerZhengPaper.Analysis.LocalMeanValueEstimate
import AxlerZhengPaper.Analysis.DbarIntegrationByParts

/-!
# Tools for the kernel estimates (6) and (7)

* `ae_restrict_D_of_ae_weightedArea`: a property holding almost everywhere for the paper's
  measure `e^{−2Q} dA` holds Lebesgue-almost everywhere on `𝔻`.
* `inner_weightedArea_eq`, `norm_sq_weightedArea_eq`: the inner product and norm of
  `L²(𝔻, e^{−2Q} dA)` as Lebesgue integrals over `𝔻`, through any representatives.
* `Complex.hasWeakDbar_of_contDiffOn`: a `C¹` function solves `∂̄F = ∂F/∂z̄` weakly.
* `sq_mul_exp_le_integral`: the local mean estimate (C) with the right side
  dominated by an integrable function on `𝔻`.
-/

noncomputable section
open MeasureTheory Metric Complex ComplexConjugate Set
open scoped ENNReal InnerProductSpace ContDiff

namespace Complex

/-- PAPER: Main Axler Zheng.tex:81-100 (F extended by zero; classical ∂̄ is weak ∂̄)
A `C¹` function on an open set solves `∂̄F = ∂F/∂z̄` weakly there. -/
theorem hasWeakDbar_of_contDiffOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {F : ℂ → ℂ}
    (hF : ContDiffOn ℝ 1 F Ω) : HasWeakDbar Ω F (dzbar F) := by
  refine ⟨hF.continuousOn.locallyIntegrableOn hΩ.measurableSet, ?_, fun φ hφ hφc hφΩ => ?_⟩
  · have h0 : ContDiffOn ℝ 0 (dzbar F) Ω :=
      ContDiffOn.dzbar (n := 0) (by simpa using hF) hΩ
    exact h0.continuousOn.locallyIntegrableOn hΩ.measurableSet
  · rw [integral_dzbar_mul hΩ hF (hφ.of_le (by exact_mod_cast le_top)).contDiffOn hφc hφΩ,
      neg_neg]

end Complex

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ}

theorem aemeasurable_exp_two_mul (hQ : ContinuousOn Q D) :
    AEMeasurable (fun z => Real.exp (-(2 * Q z))) (volume.restrict D) :=
  (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hQ).neg).aemeasurable
    measurableSet_ball

/-- PAPER: Main Axler Zheng.tex:26-37 -/
theorem ae_restrict_D_of_ae_weightedArea (hQ : ContinuousOn Q D) {p : ℂ → Prop}
    (h : ∀ᵐ x ∂WeightedArea Q, p x) : ∀ᵐ x ∂volume.restrict D, p x := by
  rw [weightedArea_eq_smul, Measure.ae_ennreal_smul_measure_iff (by simp [Real.pi_pos])] at h
  exact (absolutelyContinuous_weightedMeasure measurableSet_ball (aemeasurable_exp_two_mul hQ)
    (fun z _ => Real.exp_pos _)).ae_le h

/-- PAPER: Main Axler Zheng.tex:26-37
The inner product of `L²(𝔻, e^{−2Q} dA)` through representatives. -/
theorem inner_weightedArea_eq (hQ : ContinuousOn Q D) {F G : Lp ℂ 2 (WeightedArea Q)}
    {f g : ℂ → ℂ} (hf : (F : ℂ → ℂ) =ᵐ[WeightedArea Q] f)
    (hg : (G : ℂ → ℂ) =ᵐ[WeightedArea Q] g) :
    ⟪F, G⟫_ℂ = ((1 / Real.pi : ℝ) : ℂ) *
      ∫ x in D, (Real.exp (-(2 * Q x)) : ℂ) * (conj (f x) * g x) := by
  calc ⟪F, G⟫_ℂ = ∫ x, conj (f x) * g x ∂WeightedArea Q := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf, hg] with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
    _ = (ENNReal.ofReal (1 / Real.pi)).toReal •
          ∫ x, conj (f x) * g x ∂(weightedMeasure volume D fun z => Real.exp (-(2 * Q z))) := by
        rw [← integral_smul_measure, ← weightedArea_eq_smul]
    _ = _ := by
        rw [integral_weightedMeasure (s := D) (show MeasurableSet D from measurableSet_ball)
          (aemeasurable_exp_two_mul hQ) (fun z _ => Real.exp_pos _),
          ENNReal.toReal_ofReal (by positivity), real_smul]
        simp_rw [real_smul]

/-- PAPER: Main Axler Zheng.tex:26-37
The squared norm of `L²(𝔻, e^{−2Q} dA)` through a representative. -/
theorem norm_sq_weightedArea_eq (hQ : ContinuousOn Q D) {F : Lp ℂ 2 (WeightedArea Q)}
    {f : ℂ → ℂ} (hf : (F : ℂ → ℂ) =ᵐ[WeightedArea Q] f) :
    ‖F‖ ^ 2 = 1 / Real.pi * ∫ x in D, Real.exp (-(2 * Q x)) * ‖f x‖ ^ 2 := by
  have h := inner_weightedArea_eq hQ hf hf
  rw [inner_self_eq_norm_sq_to_K] at h
  have e : ∀ x, (Real.exp (-(2 * Q x)) : ℂ) * (conj (f x) * f x) =
      ((Real.exp (-(2 * Q x)) * ‖f x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.conj_mul', ofReal_mul, ofReal_pow]
  have h' : ∫ x in D, (Real.exp (-(2 * Q x)) : ℂ) * (conj (f x) * f x) =
      ((∫ x in D, Real.exp (-(2 * Q x)) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1; funext x; exact e x
  rw [h'] at h
  exact Complex.ofReal_injective (by rw [ofReal_pow, ofReal_mul]; exact h)

/-- PAPER: Main Axler Zheng.tex:81-86 (the local mean estimate (C))
**Local mean estimate, integrated form.** If `g` is holomorphic near `closedBall z r ⊆ 𝔻`,
`ΔQ ≤ A` there, and `|g|² e^{−2Q} ≤ w` on `ball z r` for some nonnegative `w` integrable on `𝔻`,
then `π r² |g(z)|² e^{−2Q(z)} ≤ e^{A r²/2} ∫_𝔻 w`. -/
theorem sq_mul_exp_le_integral (hQ : ContDiffOn ℝ 2 Q D) {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hUD : U ⊆ D) (hg : DifferentiableOn ℂ g U) {z : ℂ} {r A : ℝ} (hr : 0 < r)
    (hR : closedBall z r ⊆ U) (hA0 : 0 ≤ A)
    (hA : ∀ x ∈ closedBall z r, Laplacian.laplacian Q x ≤ A) {w : ℂ → ℝ}
    (hw : ∀ x ∈ ball z r, ‖g x‖ ^ 2 * Real.exp (-2 * Q x) ≤ w x) (hw0 : ∀ x ∈ D, 0 ≤ w x)
    (hwi : IntegrableOn w D) :
    Real.pi * r ^ 2 * (‖g z‖ ^ 2 * Real.exp (-2 * Q z)) ≤
      Real.exp (A * r ^ 2 / 2) * ∫ x in D, w x := by
  have h := local_weighted_mean_bound hU hg (hQ.mono hUD) hr hR hA0 hA
  have hball : ball z r ⊆ D := ball_subset_closedBall.trans (hR.trans hUD)
  have h1 : ∫⁻ x in ball z r, ENNReal.ofReal (‖g x‖ ^ 2 * Real.exp (-2 * Q x)) ≤
      ∫⁻ x in ball z r, ENNReal.ofReal (w x) :=
    setLIntegral_mono' measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal (hw x hx)
  have h2 : ∫⁻ x in ball z r, ENNReal.ofReal (w x) ≤ ∫⁻ x in D, ENNReal.ofReal (w x) :=
    lintegral_mono_set hball
  have h3 : ∫⁻ x in D, ENNReal.ofReal (w x) = ENNReal.ofReal (∫ x in D, w x) :=
    (ofReal_integral_eq_lintegral_ofReal hwi
      ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall hw0))).symm
  have hI : 0 ≤ ∫ x in D, w x := setIntegral_nonneg measurableSet_ball hw0
  have h4 := h.trans (mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3.le)) (by positivity))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le hI)] at h4
  exact h4

end AxlerZhengPaper.Analysis
