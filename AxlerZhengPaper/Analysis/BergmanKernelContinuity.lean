import AxlerZhengPaper.Analysis.BergmanEvaluation
import AxlerZhengPaper.Analysis.Montel

/-!
# Norm continuity of the reproducing kernel

Under a continuous local evaluation bound, `z ↦ K_z` is locally Lipschitz from the disk
into the Bergman space. With `f = K_w - K_z` the reproducing property gives
`‖f‖² = f(w) - f(z)`, and the Cauchy-type estimate for the holomorphic representative of
`f`, bounded by `M ‖f‖` near `z`, gives `‖f‖ ≤ C |w - z|`.
-/

noncomputable section
open Metric

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ} {B : D → ℝ}

/-- PAPER: Main Axler Zheng.tex:32,184-188
The reproducing kernel is locally Lipschitz in norm. -/
theorem bergmanKernelLipschitz (hb : bergmanEvalControl Q B) (hc : Continuous B) (z : D) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ w : D, ‖w.val - z.val‖ < r →
      ‖K Q w - K Q z‖ ≤ C * ‖w.val - z.val‖ := by
  obtain ⟨e, he, heD⟩ := Metric.isOpen_iff.mp (isOpen_ball : IsOpen D) z.val z.2
  obtain ⟨r', hr', hr'B⟩ := Metric.continuous_iff.mp hc z 1 one_pos
  set r := min (e / 2) (r' / 2) with hr
  have hr0 : 0 < r := lt_min (half_pos he) (half_pos hr')
  set M := |B z| + 1 with hM
  refine ⟨r, hr0, M / r, fun w hw => ?_⟩
  set f := K Q w - K Q z with hf
  obtain ⟨g, hg, hge⟩ := f.property
  have hgw := bergmanKernelSpec hb hc f g hg hge w
  have hgz := bergmanKernelSpec hb hc f g hg hge z
  have hin : inner ℂ f f = g w.val - g z.val := by
    have : inner ℂ (K Q w - K Q z) f = g w.val - g z.val := by
      rw [inner_sub_left, hgw, hgz]
    exact this
  have hnorm : ‖f‖ ^ 2 = ‖g w.val - g z.val‖ := by
    rw [← hin, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg f)]
  -- `g` is bounded by `M ‖f‖` on `ball z (2r)`
  have h2r : 2 * r ≤ e := by have := min_le_left (e / 2) (r' / 2); linarith
  have h2r' : 2 * r ≤ r' := by have := min_le_right (e / 2) (r' / 2); linarith
  have hsub : ball z.val (2 * r) ⊆ D := (ball_subset_ball h2r).trans heD
  have hbd : ∀ x ∈ ball z.val (2 * r), ‖g x‖ ≤ M * ‖f‖ := by
    intro x hx
    have hxD := hsub hx
    have h1 := hb f g hg hge ⟨x, hxD⟩
    have h2 : dist (⟨x, hxD⟩ : D) z < r' := by
      rw [Subtype.dist_eq]; exact (mem_ball.mp hx).trans_le h2r'
    have h3 := hr'B _ h2
    rw [Real.dist_eq] at h3
    have h4 : B ⟨x, hxD⟩ ≤ M := by
      have := (abs_lt.mp h3).2
      have := le_abs_self (B z)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  have hwball : w.val ∈ ball z.val (2 * r) := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hlip := Complex.dist_le_of_norm_le_of_differentiableOn_ball (hg.mono hsub) hbd hwball
  rw [dist_eq_norm, dist_eq_norm] at hlip
  have hkey : ‖f‖ ^ 2 ≤ M / r * ‖w.val - z.val‖ * ‖f‖ := by
    rw [hnorm]
    calc ‖g w.val - g z.val‖ ≤ 2 * (M * ‖f‖) / (2 * r) * ‖w.val - z.val‖ := hlip
      _ = M / r * ‖w.val - z.val‖ * ‖f‖ := by field_simp
  rcases (norm_nonneg f).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- PAPER: Main Axler Zheng.tex:32,184-188
The reproducing kernel is norm continuous on the disk. -/
theorem bergmanKernelContinuous (hb : bergmanEvalControl Q B) (hc : Continuous B) :
    Continuous (K Q) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨r, hr, C, hC⟩ := bergmanKernelLipschitz hb hc z
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous fun w : D => ‖w.val - z.val‖ :=
    (continuous_subtype_val.sub continuous_const).norm
  have hlim : Filter.Tendsto (fun w : D => C * ‖w.val - z.val‖) (nhds z) (nhds 0) := by
    have : Filter.Tendsto (fun w : D => ‖w.val - z.val‖) (nhds z) (nhds 0) := by
      simpa using hcont.tendsto z
    simpa using this.const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ w : D in nhds z, ‖w.val - z.val‖ < r := by
    have := hcont.tendsto z
    simp only [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds hr)
  filter_upwards [hev] with w hw using hC w hw

end AxlerZhengPaper.Analysis
