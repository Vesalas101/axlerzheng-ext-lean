import AxlerZhengPaper.Analysis.SubMeanValue
import AxlerZhengPaper.Analysis.AreaSubMeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local weighted mean-value estimate

If `g` is holomorphic and `Q` is `C²` near a closed disk `closedBall z r`, and the
Laplacian of `Q` is at most `A ≥ 0` there, then

  `π r² |g(z)|² e^{-2Q(z)} ≤ e^{A r²/2} ∫_{D(z,r)} |g|² e^{-2Q} dm`.

This is the local estimate behind the upper half of the diagonal bound (6): the function
`|g|² e^{-2Q + A|w-z|²/2}` is subharmonic on the disk.
-/

noncomputable section
open Real Complex Metric MeasureTheory Set
open scoped ENNReal

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: The Laplacian of `w ↦ ‖w - z‖²` is `4`.
TEXLINE: Main Axler Zheng.tex:81-86 -/
theorem laplacian_norm_sub_sq (z x : ℂ) :
    Laplacian.laplacian (fun w : ℂ => ‖w - z‖ ^ 2) x = 4 := by
  set n := fun w : ℂ => ‖w - z‖ ^ 2 with hn_def
  have hn : ContDiff ℝ 2 n := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hD : ∀ y w, fderiv ℝ n y w = 2 * inner ℝ (y - z) w := by
    intro y w
    have h := (((hasFDerivAt_id y).sub_const z).norm_sq)
    rw [show n = fun x => ‖id x - z‖ ^ 2 from rfl, h.fderiv]
    simp
    ring
  have key : ∀ v w, fderiv ℝ (fderiv ℝ n) x v w = 2 * inner ℝ v w := by
    intro v w
    have h1 : HasFDerivAt (fderiv ℝ n) (fderiv ℝ (fderiv ℝ n) x) x :=
      ((hn.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
    have h2 := h1.clm_apply (hasFDerivAt_const w x)
    have h3 : HasFDerivAt (fun y => fderiv ℝ n y w) ((2:ℝ) • innerSL ℝ w) x := by
      have : (fun y => fderiv ℝ n y w) = fun y => 2 * inner ℝ (y - z) w := by
        funext y; rw [hD]
      rw [this]
      have := (((hasFDerivAt_id x).sub_const z).inner ℝ (hasFDerivAt_const w x)).const_mul 2
      refine this.congr_fderiv ?_
      ext v
      simp [fderivInnerCLM_apply, real_inner_comm]
    have := congrArg (fun L => L v) (h2.unique h3)
    simpa [real_inner_comm] using this
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  simp [key]
  norm_num

/-- INTERNAL: The local weighted mean-value estimate on a disk where `ΔQ ≤ A`.
TEXLINE: Main Axler Zheng.tex:81-86 -/
theorem local_weighted_mean_bound {g : ℂ → ℂ} {Q : ℂ → ℝ} {U : Set ℂ} {z : ℂ} {r A : ℝ}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (hQ : ContDiffOn ℝ 2 Q U) (hr : 0 < r)
    (hR : closedBall z r ⊆ U) (hA0 : 0 ≤ A)
    (hA : ∀ x ∈ closedBall z r, Laplacian.laplacian Q x ≤ A) :
    ENNReal.ofReal (π * r ^ 2 * (‖g z‖ ^ 2 * Real.exp (-2 * Q z))) ≤
      ENNReal.ofReal (Real.exp (A * r ^ 2 / 2)) *
        ∫⁻ w in ball z r, ENNReal.ofReal (‖g w‖ ^ 2 * Real.exp (-2 * Q w)) := by
  set n : ℂ → ℝ := fun w => ‖w - z‖ ^ 2 with hn_def
  have hn : ContDiff ℝ 2 n := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  set v : ℂ → ℝ := (-2 : ℝ) • Q + (A / 2) • n with hv_def
  have hv : ContDiffOn ℝ 2 v U := (hQ.const_smul (-2 : ℝ)).add (hn.contDiffOn.const_smul (A / 2))
  have hvx : ∀ w, v w = -2 * Q w + A / 2 * ‖w - z‖ ^ 2 := fun w => by
    simp [hv_def, hn_def, smul_eq_mul]
  have hΔ : ∀ x ∈ closedBall z r, 0 ≤ Laplacian.laplacian v x := by
    intro x hx
    have hQx : ContDiffAt ℝ 2 Q x := hQ.contDiffAt (hU.mem_nhds (hR hx))
    have h1 : ContDiffAt ℝ 2 ((-2 : ℝ) • Q) x := hQx.const_smul (-2 : ℝ)
    have h2 : ContDiffAt ℝ 2 ((A / 2) • n) x := hn.contDiffAt.const_smul (A / 2)
    rw [hv_def, h1.laplacian_add h2,
      InnerProductSpace.laplacian_smul _ hQx, InnerProductSpace.laplacian_smul _ hn.contDiffAt,
      hn_def, laplacian_norm_sub_sq,
      smul_eq_mul, smul_eq_mul]
    linarith [hA x hx]
  set F : ℂ → ℝ := fun w => ‖g w‖ ^ 2 * Real.exp (v w) with hF_def
  have hmean : ∀ s ∈ Ioo 0 r, F z ≤ circleAverage F z s := by
    intro s hs
    have hsub : closedBall z s ⊆ closedBall z r := closedBall_subset_closedBall hs.2.le
    exact norm_sq_mul_exp_le_circleAverage hU hg hv hs.1 (hsub.trans hR)
      fun x hx => hΔ x (hsub hx)
  have hFc : ContinuousOn F (closedBall z r) :=
    ((hg.continuousOn.mono hR).norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn (hv.continuousOn.mono hR))
  have harea := ofReal_mul_le_lintegral_ball hr hFc (fun w _ => by positivity) hmean
  have hFz : F z = ‖g z‖ ^ 2 * Real.exp (-2 * Q z) := by
    simp [hF_def, hvx]
  rw [hFz] at harea
  refine harea.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hw' : ‖w - z‖ ^ 2 ≤ r ^ 2 := by
    rw [mem_ball, dist_eq_norm] at hw
    exact pow_le_pow_left₀ (norm_nonneg _) hw.le 2
  simp only [hF_def, hvx]
  rw [Real.exp_add]
  have h1 : Real.exp (A / 2 * ‖w - z‖ ^ 2) ≤ Real.exp (A * r ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc ‖g w‖ ^ 2 * (Real.exp (-2 * Q w) * Real.exp (A / 2 * ‖w - z‖ ^ 2))
      ≤ ‖g w‖ ^ 2 * (Real.exp (-2 * Q w) * Real.exp (A * r ^ 2 / 2)) := by gcongr
    _ = _ := by ring

end AxlerZhengPaper.Analysis
