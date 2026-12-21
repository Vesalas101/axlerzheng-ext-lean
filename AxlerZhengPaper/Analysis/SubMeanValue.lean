import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalAverage

/-!
# Sub-mean-value property for `C²` functions with nonnegative Laplacian

If `u : ℂ → ℝ` is `C²` on an open set containing the closed disk `closedBall c R` and
`Δ u ≥ 0` on that disk, then `u c ≤ circleAverage u c R`.

The proof is the classical polar-coordinate computation. Writing `e θ = exp (θ i)` and
`p t θ = c + t e θ`, the identity

  `d/dt (t · Du(p)(e)) = t · Δu(p) - d/dθ (Du(p)(i e))`

integrates in `θ` over a period to show that `∫ θ, Du(p t θ)(e θ) ≥ 0` for `t > 0`, and the
fundamental theorem of calculus in `t` then gives the claim.
-/

noncomputable section
open Real Complex Metric MeasureTheory Set intervalIntegral

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: For a real bilinear form on `ℂ`, the sum of the two diagonal values on an
orthonormal pair `w, i w` does not depend on the unit vector `w`.
TEXLINE: Main Axler Zheng.tex:136-160 -/
theorem bilinear_diag_rotation (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    B w w + B (I * w) (I * w) = B 1 1 + B I I := by
  have h1 : w = w.re • (1 : ℂ) + w.im • I := by
    apply Complex.ext <;> simp
  have h2 : I * w = (-w.im) • (1 : ℂ) + w.re • I := by
    apply Complex.ext <;> simp
  have hn : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [hw, Complex.normSq_apply] at this
    linarith
  generalize w.re = a at h1 h2 hn
  generalize w.im = b at h1 h2 hn
  rw [h2, h1]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  linear_combination (B 1 1 + B I I) * hn

/-- INTERNAL: The sub-mean-value inequality for a `C²` function with nonnegative Laplacian,
the textbook potential-theoretic input to the upper half of eq:diag.
TEXLINE: Main Axler Zheng.tex:81-86 -/
theorem le_circleAverage_of_laplacian_nonneg {u : ℂ → ℝ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hR0 : 0 ≤ R) (hR : closedBall c R ⊆ U)
    (hΔ : ∀ x ∈ closedBall c R, 0 ≤ Laplacian.laplacian u x) :
    u c ≤ circleAverage u c R := by
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have hDuc : ContinuousOn (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hD2c : ContinuousOn (fderiv ℝ (fderiv ℝ u)) U :=
    hD1.continuousOn_fderiv_of_isOpen hU le_rfl
  have hDu : ∀ x ∈ U, HasFDerivAt u (fderiv ℝ u x) x := fun x hx =>
    ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hDD : ∀ x ∈ U, HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x := fun x hx =>
    ((hD1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hrot0 : ∀ x (w : ℂ), ‖w‖ = 1 → fderiv ℝ (fderiv ℝ u) x w w +
      fderiv ℝ (fderiv ℝ u) x (I * w) (I * w) = Laplacian.laplacian u x := by
    intro x w hw
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply]
    simpa using bilinear_diag_rotation (fderiv ℝ (fderiv ℝ u) x) hw
  generalize fderiv ℝ (fderiv ℝ u) = D2 at hD2c hDD hrot0
  generalize fderiv ℝ u = Du at hDuc hDu hDD
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℂ, ∀ θ, e θ = exp (θ * I) := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ → ℂ, ∀ t θ, p t θ = c + t * e θ := ⟨_, fun _ _ => rfl⟩
  have he_norm : ∀ θ, ‖e θ‖ = 1 := fun θ => by rw [he, Complex.norm_exp_ofReal_mul_I]
  have hrot : ∀ x θ, D2 x (e θ) (e θ) + D2 x (I * e θ) (I * e θ) = Laplacian.laplacian u x :=
    fun x θ => hrot0 x _ (he_norm θ)
  have hpB : ∀ t ∈ Icc 0 R, ∀ θ, p t θ ∈ closedBall c R := by
    intro t ht θ
    rw [mem_closedBall, dist_eq_norm, hp, add_sub_cancel_left, norm_mul, he_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  have hpU : ∀ t ∈ Icc 0 R, ∀ θ, p t θ ∈ U := fun t ht θ => hR (hpB t ht θ)
  have he_c : Continuous e := by
    have : e = fun θ : ℝ => exp (θ * I) := funext he
    rw [this]; fun_prop
  have hp_c : Continuous (fun q : ℝ × ℝ => p q.1 q.2) := by
    have : (fun q : ℝ × ℝ => p q.1 q.2) = fun q => c + (q.1 : ℂ) * e q.2 := funext fun q => hp _ _
    rw [this]; fun_prop
  have hpt : ∀ t θ, HasDerivAt (fun t => p t θ) (e θ) t := by
    intro t θ
    have h := ((hasDerivAt_id t).ofReal_comp.mul_const (e θ)).const_add c
    simp only [id, Complex.ofReal_one, one_mul] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hp s θ)
  have he' : ∀ θ, HasDerivAt e (I * e θ) θ := by
    intro θ
    have h := ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
    simp only [id, Complex.ofReal_one, one_mul] at h
    rw [he, mul_comm]
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => he s)
  have hpθ : ∀ t θ, HasDerivAt (fun θ => p t θ) ((t : ℝ) • (I * e θ)) θ := by
    intro t θ
    have h := ((he' θ).const_mul (t : ℂ)).const_add c
    rw [Complex.real_smul]
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hp t s)
  have heI : ∀ θ, HasDerivAt (fun θ => I * e θ) (-(e θ)) θ := by
    intro θ
    have := (he' θ).const_mul I
    convert this using 1
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  -- radial derivative
  have hG1 : ∀ θ, ∀ t ∈ Icc 0 R, HasDerivAt (fun t => u (p t θ)) (Du (p t θ) (e θ)) t :=
    fun θ t ht => (hDu _ (hpU t ht θ)).comp_hasDerivAt t (hpt t θ)
  have hG2 : ∀ θ, ∀ t ∈ Icc 0 R, HasDerivAt (fun t => t * Du (p t θ) (e θ))
      (Du (p t θ) (e θ) + t * D2 (p t θ) (e θ) (e θ)) t := by
    intro θ t ht
    have hc : HasDerivAt (fun s => Du (p s θ)) (D2 (p t θ) (e θ)) t :=
      (hDD _ (hpU t ht θ)).comp_hasDerivAt t (hpt t θ)
    have h : HasDerivAt (fun s => Du (p s θ) (e θ)) (D2 (p t θ) (e θ) (e θ) + Du (p t θ) 0) t :=
      hc.clm_apply (hasDerivAt_const t (e θ))
    have h2 := (hasDerivAt_id t).mul h
    simp only [id, one_mul, map_zero, add_zero] at h2
    exact h2
  have hH : ∀ t ∈ Icc 0 R, ∀ θ, HasDerivAt (fun θ => Du (p t θ) (I * e θ))
      (t * D2 (p t θ) (I * e θ) (I * e θ) - Du (p t θ) (e θ)) θ := by
    intro t ht θ
    have hc : HasDerivAt (fun s => Du (p t s)) (D2 (p t θ) ((t : ℝ) • (I * e θ))) θ :=
      (hDD _ (hpU t ht θ)).comp_hasDerivAt θ (hpθ t θ)
    have h : HasDerivAt (fun s => Du (p t s) (I * e s))
        (D2 (p t θ) ((t : ℝ) • (I * e θ)) (I * e θ) + Du (p t θ) (-(e θ))) θ :=
      hc.clm_apply (heI θ)
    simp only [map_smul, map_neg, ContinuousLinearMap.smul_apply, smul_eq_mul] at h
    rw [sub_eq_add_neg]
    exact h
  -- continuity on the closed annulus parameter region, in the order (θ, t)
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 R with hS
  have hmap : MapsTo (fun q : ℝ × ℝ => p q.2 q.1) S U := fun q hq => hpU q.2 hq.2 q.1
  have hpc' : Continuous (fun q : ℝ × ℝ => p q.2 q.1) := hp_c.comp continuous_swap
  have hec : Continuous (fun q : ℝ × ℝ => e q.1) := he_c.comp continuous_fst
  have hIec : Continuous (fun q : ℝ × ℝ => I * e q.1) := continuous_const.mul hec
  have hc1 : ContinuousOn (fun q : ℝ × ℝ => Du (p q.2 q.1) (e q.1)) S :=
    (hDuc.comp hpc'.continuousOn hmap).clm_apply hec.continuousOn
  have hc2 : ContinuousOn (fun q : ℝ × ℝ => D2 (p q.2 q.1) (e q.1) (e q.1)) S :=
    ((hD2c.comp hpc'.continuousOn hmap).clm_apply hec.continuousOn).clm_apply hec.continuousOn
  have hc3 : ContinuousOn (fun q : ℝ × ℝ => D2 (p q.2 q.1) (I * e q.1) (I * e q.1)) S :=
    ((hD2c.comp hpc'.continuousOn hmap).clm_apply hIec.continuousOn).clm_apply
      hIec.continuousOn
  have hcΔ : ContinuousOn (fun q : ℝ × ℝ => Laplacian.laplacian u (p q.2 q.1)) S := by
    have : (fun q : ℝ × ℝ => Laplacian.laplacian u (p q.2 q.1)) =
        fun q => D2 (p q.2 q.1) (e q.1) (e q.1) + D2 (p q.2 q.1) (I * e q.1) (I * e q.1) :=
      funext fun q => (hrot _ _).symm
    rw [this]; exact hc2.add hc3
  have hct : ContinuousOn (fun q : ℝ × ℝ => q.2) S := continuous_snd.continuousOn
  have hslice : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F S → ∀ τ ∈ Icc 0 R,
      Continuous (fun θ => F (θ, τ)) := fun hF τ hτ =>
    hF.comp_continuous (continuous_id.prodMk continuous_const) fun θ => ⟨trivial, hτ⟩
  have hsliceT : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F S → ∀ θ,
      ContinuousOn (fun τ => F (θ, τ)) (Icc 0 R) := fun hF θ =>
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ => ⟨trivial, hτ⟩
  have hrect : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F S → ∀ t ∈ Icc 0 R,
      IntegrableOn F (uIoc 0 (2 * π) ×ˢ uIoc 0 t) := by
    intro F hF t ht
    have hsub : uIcc 0 (2 * π) ×ˢ Icc 0 t ⊆ S :=
      prod_mono (subset_univ _) (Icc_subset_Icc le_rfl ht.2)
    refine ((hF.mono hsub).integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)).mono_set ?_
    refine prod_mono uIoc_subset_uIcc ?_
    rw [uIoc_of_le ht.1]
    exact Ioc_subset_Icc_self
  have hper : ∀ τ, Du (p τ (2 * π)) (I * e (2 * π)) = Du (p τ 0) (I * e 0) := by
    intro τ
    have h : e (2 * π) = e 0 := by
      rw [he, he]
      push_cast
      rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]
    rw [hp, hp, h]
  -- Step A: the angular average of `d/dt (t Du(p)(e))` is the average of `t Δu`.
  have hA : ∀ τ ∈ Icc 0 R, 0 ≤ ∫ θ in (0 : ℝ)..2 * π,
      (Du (p τ θ) (e θ) + τ * D2 (p τ θ) (e θ) (e θ)) := by
    intro τ hτ
    have heq : ∀ θ, Du (p τ θ) (e θ) + τ * D2 (p τ θ) (e θ) (e θ) =
        τ * Laplacian.laplacian u (p τ θ) -
          (τ * D2 (p τ θ) (I * e θ) (I * e θ) - Du (p τ θ) (e θ)) := by
      intro θ
      rw [← hrot]
      ring
    simp_rw [heq]
    have i1 : IntervalIntegrable (fun θ => τ * Laplacian.laplacian u (p τ θ)) volume 0 (2 * π) :=
      (continuous_const.mul (hslice hcΔ τ hτ)).intervalIntegrable _ _
    have i2 : IntervalIntegrable
        (fun θ => τ * D2 (p τ θ) (I * e θ) (I * e θ) - Du (p τ θ) (e θ)) volume 0 (2 * π) :=
      ((continuous_const.mul (hslice hc3 τ hτ)).sub (hslice hc1 τ hτ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hH τ hτ θ) i2, hper, sub_self,
      sub_zero]
    exact intervalIntegral.integral_nonneg two_pi_pos.le
      fun θ _ => mul_nonneg hτ.1 (hΔ _ (hpB τ hτ θ))
  -- Step B: the angular average of `t Du(p)(e)` is nonnegative.
  have hB : ∀ t ∈ Icc 0 R, 0 ≤ ∫ θ in (0 : ℝ)..2 * π, t * Du (p t θ) (e θ) := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Icc 0 R := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
    have hftc : ∀ θ, t * Du (p t θ) (e θ) =
        ∫ τ in (0 : ℝ)..t, (Du (p τ θ) (e θ) + τ * D2 (p τ θ) (e θ) (e θ)) := by
      intro θ
      have hint : ContinuousOn (fun τ => Du (p τ θ) (e θ) + τ * D2 (p τ θ) (e θ) (e θ))
          (uIcc 0 t) := (hsliceT (hc1.add (hct.mul hc2)) θ).mono hsub
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => hG2 θ τ (hsub hτ))
        hint.intervalIntegrable]
      simp
    simp_rw [hftc]
    have hI := hrect (F := Function.uncurry fun θ τ =>
      Du (p τ θ) (e θ) + τ * D2 (p τ θ) (e θ) (e θ)) (hc1.add (hct.mul hc2)) t ht
    rw [intervalIntegral_intervalIntegral_swap hI]
    refine intervalIntegral.integral_nonneg ht.1 fun τ hτ => ?_
    exact hA τ ⟨hτ.1, hτ.2.trans ht.2⟩
  -- Step C: divide by `t > 0`.
  have hC : ∀ t ∈ Ioc 0 R, 0 ≤ ∫ θ in (0 : ℝ)..2 * π, Du (p t θ) (e θ) := by
    intro t ht
    have h := hB t (Ioc_subset_Icc_self ht)
    rw [intervalIntegral.integral_const_mul] at h
    exact (mul_nonneg_iff_of_pos_left ht.1).mp h
  -- Step D: integrate in the radius.
  have hD : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, (u (p R θ) - u c) := by
    have hftc : ∀ θ, u (p R θ) - u c = ∫ t in (0 : ℝ)..R, Du (p t θ) (e θ) := by
      intro θ
      have hsub : uIcc 0 R ⊆ Icc 0 R := by rw [uIcc_of_le hR0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hG1 θ t (hsub ht))
        (((hsliceT hc1 θ).mono hsub).intervalIntegrable)]
      rw [hp 0 θ]
      simp
    simp_rw [hftc]
    have hI := hrect (F := Function.uncurry fun θ t => Du (p t θ) (e θ)) hc1 R ⟨hR0, le_rfl⟩
    rw [intervalIntegral_intervalIntegral_swap hI,
      intervalIntegral.integral_of_le hR0]
    exact setIntegral_nonneg measurableSet_Ioc hC
  have hcirc : ∀ θ, circleMap c R θ = p R θ := fun θ => by rw [hp, he]; rfl
  have hu_c : Continuous (fun θ => u (p R θ)) :=
    (hu.continuousOn.comp_continuous (hp_c.comp (continuous_const.prodMk continuous_id))
      fun θ => hpU R ⟨hR0, le_rfl⟩ θ)
  rw [intervalIntegral.integral_sub (hu_c.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hD
  rw [circleAverage_def, smul_eq_mul]
  simp_rw [hcirc]
  rw [le_inv_mul_iff₀ two_pi_pos]
  linarith

/-- INTERNAL: The sub-mean-value inequality for `‖g‖² e^v` with `g` holomorphic and `v`
a `C²` function with nonnegative Laplacian. This is the subharmonicity of
`|g|² e^{-2Q + A|w-c|²/2}` used for the upper half of eq:diag.
TEXLINE: Main Axler Zheng.tex:81-86 -/
theorem norm_sq_mul_exp_le_circleAverage {g : ℂ → ℂ} {v : ℂ → ℝ} {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (hv : ContDiffOn ℝ 2 v U) (hR0 : 0 < R)
    (hR : closedBall c R ⊆ U) (hΔ : ∀ x ∈ closedBall c R, 0 ≤ Laplacian.laplacian v x) :
    ‖g c‖ ^ 2 * Real.exp (v c) ≤
      circleAverage (fun w => ‖g w‖ ^ 2 * Real.exp (v w)) c R := by
  have hRabs : |R| = R := abs_of_pos hR0
  have hsph : sphere c |R| ⊆ U := by rw [hRabs]; exact sphere_subset_closedBall.trans hR
  have hFc : ContinuousOn (fun w => ‖g w‖ ^ 2 * Real.exp (v w)) (sphere c |R|) :=
    ((hg.continuousOn.norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn hv.continuousOn)).mono hsph
  by_cases hgc : g c = 0
  · rw [hgc, norm_zero, zero_pow two_ne_zero, zero_mul]
    exact circleAverage_nonneg_of_nonneg fun x _ => by positivity
  have hgA : AnalyticOnNhd ℂ g (closedBall c |R|) := by
    rw [hRabs]; exact (hg.analyticOnNhd hU).mono hR
  have hlog : Real.log ‖g c‖ ≤ circleAverage (fun w => Real.log ‖g w‖) c R := by
    rw [hgA.circleAverage_log_norm hR0.ne' hgc]
    refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
    by_cases hu : u ∈ closedBall c |R|
    · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgA u) ?_
      rcases eq_or_ne u c with rfl | huc
      · simp
      · refine Real.log_nonneg ?_
        have hd : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc.symm)
        have hle : ‖c - u‖ ≤ R := by
          rw [← hRabs, norm_sub_rev, ← dist_eq_norm]; exact hu
        rw [← div_eq_mul_inv, one_le_div hd]
        exact hle
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      simp
  have hvc : v c ≤ circleAverage v c R :=
    le_circleAverage_of_laplacian_nonneg hU hv hR0.le hR hΔ
  have hi1 : CircleIntegrable (fun w => Real.log ‖g w‖) c R :=
    (hgA.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hi2 : CircleIntegrable v c R := ContinuousOn.circleIntegrable' (hv.continuousOn.mono hsph)
  have hi1' : CircleIntegrable (fun w => 2 * Real.log ‖g w‖) c R := hi1.const_mul 2
  set φ : ℂ → ℝ := fun w => 2 * Real.log ‖g w‖ + v w with hφ_def
  have hiφ : CircleIntegrable φ c R := hi1'.add hi2
  have hφ : φ c ≤ circleAverage φ c R := by
    have h : circleAverage φ c R =
        2 * circleAverage (fun w => Real.log ‖g w‖) c R + circleAverage v c R := by
      rw [hφ_def, circleAverage_fun_add hi1' hi2]
      congr 1
      have := circleAverage_fun_smul (c := c) (R := R) (a := (2 : ℝ))
        (f := fun w => Real.log ‖g w‖)
      simpa [smul_eq_mul] using this
    rw [h]
    simp only [hφ_def]
    linarith
  have hexp : ∀ w, g w ≠ 0 → Real.exp (φ w) = ‖g w‖ ^ 2 * Real.exp (v w) := by
    intro w hw
    have hpos : 0 < ‖g w‖ := norm_pos_iff.mpr hw
    simp only [hφ_def]
    rw [Real.exp_add, show (2 : ℝ) * Real.log ‖g w‖ = ((2 : ℕ) : ℝ) * Real.log ‖g w‖ by norm_num,
      Real.exp_nat_mul, Real.exp_log hpos]
  have hcod : (fun w => Real.exp (φ w)) =ᶠ[Filter.codiscreteWithin (sphere c |R|)]
      (fun w => ‖g w‖ ^ 2 * Real.exp (v w)) := by
    have h0 : g ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (closedBall c |R|) :=
      hgA.preimage_zero_mem_codiscreteWithin hgc (mem_closedBall_self (abs_nonneg R))
        ⟨nonempty_closedBall.mpr (abs_nonneg R), (convex_closedBall c |R|).isPreconnected⟩
    filter_upwards [Filter.codiscreteWithin_mono sphere_subset_closedBall h0] with w hw
    exact hexp w hw
  have hiexp : CircleIntegrable (fun w => Real.exp (φ w)) c R :=
    (ContinuousOn.circleIntegrable' hFc).congr_codiscreteWithin (Filter.EventuallyEq.symm hcod)
  have hJ : Real.exp (circleAverage φ c R) ≤ circleAverage (fun w => Real.exp (φ w)) c R := by
    rw [circleAverage_eq_intervalAverage, circleAverage_eq_intervalAverage]
    exact convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
      (by simp [Real.volume_uIoc, Real.pi_pos]) (by simp [Real.volume_uIoc, ENNReal.mul_eq_top])
      (Filter.Eventually.of_forall fun _ => mem_univ _) (intervalIntegrable_iff.mp hiφ)
      (intervalIntegrable_iff.mp hiexp)
  calc ‖g c‖ ^ 2 * Real.exp (v c) = Real.exp (φ c) := (hexp c hgc).symm
    _ ≤ Real.exp (circleAverage φ c R) := Real.exp_le_exp.mpr hφ
    _ ≤ circleAverage (fun w => Real.exp (φ w)) c R := hJ
    _ = _ := circleAverage_congr_codiscreteWithin hcod hR0.ne'

end AxlerZhengPaper.Analysis
