import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# From circle means to disk means

If a nonnegative function, continuous on a closed disk, is dominated at the center by all
its circle averages over smaller radii, then the center value times the area of the disk
is at most the (Lebesgue) integral over the open disk. The proof integrates the circle
inequality in polar coordinates.
-/

noncomputable section
open Real Complex Metric MeasureTheory Set
open scoped ENNReal

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: Integrating the circle sub-mean-value inequality over radii gives the area
sub-mean-value inequality, stated with Lebesgue measure.
TEXLINE: Main Axler Zheng.tex:81-86 -/
theorem ofReal_mul_le_lintegral_ball {F : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ContinuousOn F (closedBall c r)) (hF0 : ∀ w ∈ closedBall c r, 0 ≤ F w)
    (hmean : ∀ s ∈ Ioo 0 r, F c ≤ circleAverage F c s) :
    ENNReal.ofReal (π * r ^ 2 * F c) ≤ ∫⁻ w in ball c r, ENNReal.ofReal (F w) := by
  classical
  set H : ℂ → ℝ≥0∞ := (ball c r).indicator fun w => ENNReal.ofReal (F w) with hH
  have hHm : Measurable H := by
    have h := ContinuousOn.measurable_piecewise (s := ball c r)
      (f := fun w => ENNReal.ofReal (F w)) (g := fun _ => (0 : ℝ≥0∞))
      ((ENNReal.continuous_ofReal.comp_continuousOn hF).mono ball_subset_closedBall)
      continuousOn_const measurableSet_ball
    have he : H = (ball c r).piecewise (fun w => ENNReal.ofReal (F w)) (fun _ => 0) := by
      rw [hH, ← Set.piecewise_eq_indicator]; rfl
    rw [he]; exact h
  have hpol : ∀ p : ℝ × ℝ, c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
    intro p
    rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
    push_cast
    ring
  rw [← lintegral_indicator measurableSet_ball, ← hH,
    ← lintegral_add_left_eq_self H c,
    ← Complex.lintegral_comp_polarCoord_symm (fun w => H (c + w)),
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • H (c + Complex.polarCoord.symm p)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul ?_
    have hc : Continuous (fun p : ℝ × ℝ => c + Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]; fun_prop
    exact hHm.comp hc.measurable
  rw [lintegral_prod _ hmeas.aemeasurable]
  -- the inner integral over angles at radius `s ∈ (0, r)`
  have hinner : ∀ s ∈ Ioo 0 r, ENNReal.ofReal (s * (2 * π * F c)) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal s • H (c + Complex.polarCoord.symm (s, θ)) := by
    intro s hs
    have hsphere : ∀ θ, circleMap c s θ ∈ closedBall c r := fun θ =>
      sphere_subset_closedBall.trans (closedBall_subset_closedBall hs.2.le)
        (by simp [abs_of_pos hs.1])
    have hball : ∀ θ, circleMap c s θ ∈ ball c r := by
      intro θ
      rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hs.1]
      exact hs.2
    have heq : ∀ θ, ENNReal.ofReal s • H (c + Complex.polarCoord.symm (s, θ)) =
        ENNReal.ofReal s * ENNReal.ofReal (F (circleMap c s θ)) := by
      intro θ
      rw [hpol, smul_eq_mul, hH, Set.indicator_of_mem (hball θ)]
    simp_rw [heq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hs.1.le]
    gcongr
    have hcont : Continuous (fun θ => F (circleMap c s θ)) :=
      hF.comp_continuous (continuous_circleMap c s) hsphere
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall fun θ => hF0 _ (hsphere θ)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    apply ENNReal.ofReal_le_ofReal
    have hper := ((periodic_circleMap c s).comp F).intervalIntegral_add_eq (-π) 0
    simp only [Function.comp_def] at hper
    rw [show -π + 2 * π = π by ring, zero_add] at hper
    rw [hper]
    have h := hmean s hs
    rw [circleAverage_def, smul_eq_mul] at h
    rw [le_inv_mul_iff₀ two_pi_pos] at h
    linarith
  calc ENNReal.ofReal (π * r ^ 2 * F c)
      = ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s * (2 * π * F c)) := by
        have hFc : 0 ≤ F c := hF0 c (mem_closedBall_self hr.le)
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · congr 1
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
            intervalIntegral.integral_mul_const, integral_id]
          ring
        · exact (continuous_id.mul continuous_const).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self
        · exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
            mul_nonneg hs.1.le (by positivity)
    _ ≤ ∫⁻ s in Ioo 0 r, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal s • H (c + Complex.polarCoord.symm (s, θ)) :=
        setLIntegral_mono' measurableSet_Ioo hinner
    _ ≤ ∫⁻ s in Ioi 0, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal s • H (c + Complex.polarCoord.symm (s, θ)) :=
        lintegral_mono_set Ioo_subset_Ioi_self

end AxlerZhengPaper.Analysis
