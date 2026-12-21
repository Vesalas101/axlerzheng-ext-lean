import AxlerZhengPaper.Analysis.SubMeanValue
import AxlerZhengPaper.Analysis.LocalMeanValueEstimate

/-!
# The maximum principle for functions with nonnegative Laplacian on a disk

A real function that is continuous on a closed disk, `C²` in the open disk with
nonnegative Laplacian there, and nonpositive on the boundary circle is nonpositive on the
whole closed disk.

The proof adds `ε ‖x - c‖²`, which makes the Laplacian strictly positive, and compares an
interior maximum with the sub-mean-value inequality `le_circleAverage_of_laplacian_nonneg`
on a small circle around it.
-/

noncomputable section
open Real Complex Metric Set

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: `‖x - c‖² - ‖x - p‖²` is affine in `x`, so its Laplacian vanishes.
TEXLINE: Main Axler Zheng.tex:150-157 -/
theorem laplacian_norm_sub_sq_sub (c p x : ℂ) :
    Laplacian.laplacian (fun w : ℂ => ‖w - c‖ ^ 2 - ‖w - p‖ ^ 2) x = 0 := by
  have h1 : ContDiff ℝ 2 (fun w : ℂ => ‖w - c‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ 2 (fun w : ℂ => ‖w - p‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have := h1.contDiffAt.laplacian_sub (x := x) h2.contDiffAt
  rw [show (fun w : ℂ => ‖w - c‖ ^ 2 - ‖w - p‖ ^ 2) =
    (fun w : ℂ => ‖w - c‖ ^ 2) - (fun w : ℂ => ‖w - p‖ ^ 2) from rfl, this,
    laplacian_norm_sub_sq, laplacian_norm_sub_sq, sub_self]

/-- PAPER: Main Axler Zheng.tex:150-157
**Maximum principle.** A function continuous on a closed disk, `C²` with nonnegative
Laplacian in the open disk, and nonpositive on the boundary circle, is nonpositive on the
closed disk. -/
theorem nonpos_of_laplacian_nonneg {v : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (hc : ContinuousOn v (closedBall c r)) (hd : ContDiffOn ℝ 2 v (ball c r))
    (hΔ : ∀ x ∈ ball c r, 0 ≤ Laplacian.laplacian v x)
    (hb : ∀ x ∈ sphere c r, v x ≤ 0) :
    ∀ x ∈ closedBall c r, v x ≤ 0 := by
  intro x hx
  have hr : 0 ≤ r := nonempty_closedBall.mp ⟨x, hx⟩
  -- it suffices to show `v x ≤ ε r²` for every `ε > 0`
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  set ε := ε' / (r ^ 2 + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hεr : ε * r ^ 2 ≤ ε' := by
    rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set w : ℂ → ℝ := fun y => v y + ε * ‖y - c‖ ^ 2 with hw
  have hwc : ContinuousOn w (closedBall c r) := hc.add (by fun_prop)
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall c r).exists_isMaxOn ⟨x, hx⟩ hwc
  suffices hx₀b : w x₀ ≤ ε * r ^ 2 by
    have h1 : w x ≤ w x₀ := hmax hx
    have h2 : 0 ≤ ε * ‖x - c‖ ^ 2 := by positivity
    simp only [hw] at h1
    linarith
  rcases (mem_closedBall_iff_norm.mp hx₀).eq_or_lt with heq | hlt
  · have := hb x₀ (mem_sphere_iff_norm.mpr heq)
    simp only [hw, heq]
    linarith
  -- an interior maximum contradicts the sub-mean-value inequality
  exfalso
  have hx₀' : x₀ ∈ ball c r := mem_ball_iff_norm.mpr hlt
  obtain ⟨e, he, heb⟩ := Metric.isOpen_iff.mp isOpen_ball x₀ hx₀'
  set s := e / 2 with hsdef
  have hs : 0 < s := half_pos he
  have hs' : closedBall x₀ s ⊆ ball c r :=
    (closedBall_subset_ball (half_lt_self he)).trans heb
  set ψ : ℂ → ℝ := fun y => v y + ε * (‖y - c‖ ^ 2 - ‖y - x₀‖ ^ 2) with hψ
  have hg : ContDiff ℝ 2 (fun y : ℂ => ‖y - c‖ ^ 2 - ‖y - x₀‖ ^ 2) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hq : ContDiff ℝ 2 (fun y : ℂ => ε * (‖y - c‖ ^ 2 - ‖y - x₀‖ ^ 2)) :=
    contDiff_const.mul hg
  have hψd : ContDiffOn ℝ 2 ψ (ball c r) := hd.add hq.contDiffOn
  have hψΔ : ∀ y ∈ closedBall x₀ s, 0 ≤ Laplacian.laplacian ψ y := by
    intro y hy
    have hyU := hs' hy
    have hvy : ContDiffAt ℝ 2 v y := hd.contDiffAt (isOpen_ball.mem_nhds hyU)
    have := hvy.laplacian_add (x := y) hq.contDiffAt
    rw [show ψ = v + fun y : ℂ => ε * (‖y - c‖ ^ 2 - ‖y - x₀‖ ^ 2) from rfl, this,
      show (fun y : ℂ => ε * (‖y - c‖ ^ 2 - ‖y - x₀‖ ^ 2)) =
        ε • (fun y : ℂ => ‖y - c‖ ^ 2 - ‖y - x₀‖ ^ 2) from rfl,
      InnerProductSpace.laplacian_smul _ hg.contDiffAt,
      laplacian_norm_sub_sq_sub, smul_zero, add_zero]
    exact hΔ y hyU
  have hsub := le_circleAverage_of_laplacian_nonneg isOpen_ball hψd hs.le hs' hψΔ
  have hψc : ContinuousOn ψ (sphere x₀ |s|) := by
    rw [abs_of_pos hs]
    exact (hψd.continuousOn.mono (sphere_subset_closedBall.trans hs'))
  have hle := circleAverage_mono_on_of_le_circle (a := w x₀ - ε * s ^ 2)
    hψc.circleIntegrable' (fun y hy => by
      rw [abs_of_pos hs] at hy
      have hyb : y ∈ closedBall c r := ball_subset_closedBall (hs' (sphere_subset_closedBall hy))
      have h1 := hmax hyb
      have h2 : ‖y - x₀‖ = s := mem_sphere_iff_norm.mp hy
      simp only [hψ, hw, h2] at h1 ⊢
      change v y + ε * ‖y - c‖ ^ 2 ≤ v x₀ + ε * ‖x₀ - c‖ ^ 2 at h1
      nlinarith)
  have hψx₀ : ψ x₀ = w x₀ := by simp [hψ, hw]
  have : 0 < ε * s ^ 2 := by positivity
  linarith

end AxlerZhengPaper.Analysis
