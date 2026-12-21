import AxlerZhengPaper.Analysis.MaximumPrinciple
import AxlerZhengPaper.Analysis.PoissonDirichlet

/-!
# Harmonic normalization on a disk

Let `u` be continuous on a closed disk `closedBall c r`, `C²` in the open disk, with
`0 ≤ Δu ≤ C` there. Then there is a holomorphic `h` on the open disk with
`C/4 (‖x - c‖² - r²) ≤ u(x) - Re h(x) ≤ 0`, so `|u - Re h| ≤ C r² / 4`.

This is the paper's harmonic normalization (Main Axler Zheng.tex:146-161), stated on an
arbitrary disk for reuse. The harmonic extension `H` of the boundary values is the real
part of the Herglotz–Riesz integral `h` of those values, so the harmonic conjugate comes
with it. The maximum principle gives `u - H ≤ 0`, and applied to the barrier
`C (‖x - c‖² - r²)/4 - (u - H)` it gives the lower bound.
-/

noncomputable section
open Real Complex Metric Set Filter Topology
open scoped Classical

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: the Herglotz–Riesz integral of `u` over the circle `sphere c r`. -/
def herglotzIntegral (u : ℂ → ℝ) (c : ℂ) (r : ℝ) (x : ℂ) : ℂ :=
  circleAverage (fun ζ => herglotzRieszKernel 0 (x - c) ζ • ((u (ζ + c) : ℝ) : ℂ)) 0 r

/-- INTERNAL: holomorphy, real part and boundary values of `herglotzIntegral`.
TEXLINE: Main Axler Zheng.tex:146-150 -/
theorem herglotzIntegral_spec {u : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn u (sphere c r)) :
    DifferentiableOn ℂ (herglotzIntegral u c r) (ball c r) ∧
    (∀ ζ₀ ∈ sphere c r, Tendsto (fun x => (herglotzIntegral u c r x).re)
      (𝓝[ball c r] ζ₀) (𝓝 (u ζ₀))) := by
  set g : ℂ → ℝ := fun ζ => u (ζ + c) with hg
  have hgc : ContinuousOn g (sphere (0 : ℂ) r) := by
    refine hc.comp (continuous_id.add continuous_const).continuousOn fun ζ hζ => ?_
    rw [mem_sphere_iff_norm, add_sub_cancel_right]
    exact mem_sphere_zero_iff_norm.mp hζ
  have hgc' : ContinuousOn g (sphere (0 : ℂ) |r|) := by rwa [abs_of_pos hr]
  have hgi : CircleIntegrable g 0 r := hgc'.circleIntegrable'
  have hgi' : CircleIntegrable (fun ζ => ((g ζ : ℝ) : ℂ)) 0 r :=
    (continuous_ofReal.comp_continuousOn hgc').circleIntegrable'
  have hmaps : MapsTo (fun x : ℂ => x - c) (ball c r) (sphere (0 : ℂ) |r|)ᶜ := by
    intro x hx hs
    rw [abs_of_pos hr, mem_sphere_zero_iff_norm] at hs
    exact (ne_of_lt (mem_ball_iff_norm.mp hx)) hs
  have hre : ∀ x ∈ ball c r,
      (herglotzIntegral u c r x).re = circleAverage (poissonKernel 0 (x - c) • g) 0 r := by
    intro x hx
    rw [herglotzIntegral, re_circleAverage_herglotzRieszKernel_smul hgi (hmaps hx),
      ← poissonKernel_eq_re_herglotzRieszKernel]
  refine ⟨(differentiableOn_circleAverage_herglotzRieszKernel_smul hgi').comp
    (differentiableOn_id.sub_const c) hmaps, fun ζ₀ hζ₀ => ?_⟩
  have hζ₀' : ζ₀ - c ∈ sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm]; exact mem_sphere_iff_norm.mp hζ₀
  have hlim := tendsto_circleAverage_poissonKernel_smul hgc hζ₀'
  have hsub : Tendsto (fun x : ℂ => x - c) (𝓝[ball c r] ζ₀) (𝓝[ball (0 : ℂ) r] (ζ₀ - c)) :=
    (continuous_sub_right c).continuousWithinAt.tendsto_nhdsWithin fun x hx => by
      rw [mem_ball_zero_iff]; exact mem_ball_iff_norm.mp hx
  have := hlim.comp hsub
  simp only [hg, sub_add_cancel] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hre x hx]
  rfl

/-- PAPER: Main Axler Zheng.tex:146-161
**Harmonic normalization on a disk.** If `u` is continuous on `closedBall c r`, `C²` on
`ball c r` and `0 ≤ Δu ≤ C` there, then some holomorphic `h` on `ball c r` satisfies
`C/4 (‖x - c‖² - r²) ≤ u x - Re (h x) ≤ 0`. -/
theorem exists_harmonic_normalization {u : ℂ → ℝ} {c : ℂ} {r C : ℝ} (hr : 0 < r)
    (hc : ContinuousOn u (closedBall c r)) (hd : ContDiffOn ℝ 2 u (ball c r))
    (hΔ0 : ∀ x ∈ ball c r, 0 ≤ Laplacian.laplacian u x)
    (hΔC : ∀ x ∈ ball c r, Laplacian.laplacian u x ≤ C) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ ∀ x ∈ ball c r,
      C / 4 * (‖x - c‖ ^ 2 - r ^ 2) ≤ u x - (h x).re ∧ u x - (h x).re ≤ 0 := by
  obtain ⟨hh, hbd⟩ := herglotzIntegral_spec hr (hc.mono sphere_subset_closedBall)
  set h := herglotzIntegral u c r with hdef
  refine ⟨h, hh, ?_⟩
  -- the real part of `h` is harmonic in the disk
  have hharm : ∀ x ∈ ball c r, InnerProductSpace.HarmonicAt (fun y => (h y).re) x :=
    fun x hx => (hh.analyticAt (isOpen_ball.mem_nhds hx)).harmonicAt_re
  -- the harmonic extension, with the boundary values of `u` on the circle
  set H : ℂ → ℝ := fun x => if x ∈ ball c r then (h x).re else u x with hH
  have hHb : ∀ x ∈ ball c r, H x = (h x).re := fun x hx => if_pos hx
  have hHs : ∀ x ∈ sphere c r, H x = u x := fun x hx => by
    have : x ∉ ball c r := fun h' =>
      (ne_of_lt (mem_ball_iff_norm.mp h')) (mem_sphere_iff_norm.mp hx)
    exact if_neg this
  have hHc : ContinuousOn H (closedBall c r) := by
    intro x hx
    by_cases hxb : x ∈ ball c r
    · have hev : (fun y => (h y).re) =ᶠ[𝓝 x] H := by
        filter_upwards [isOpen_ball.mem_nhds hxb] with y hy using (hHb y hy).symm
      exact (((hharm x hxb).1.continuousAt).congr hev).continuousWithinAt
    · have hxs : x ∈ sphere c r := by
        rw [← ball_union_sphere] at hx
        exact hx.resolve_left hxb
      rw [ContinuousWithinAt, ← ball_union_sphere, nhdsWithin_union, hHs x hxs]
      refine tendsto_sup.mpr ⟨(hbd x hxs).congr' ?_, ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with y hy using (hHb y hy).symm
      · have hu : Tendsto u (𝓝[sphere c r] x) (𝓝 (u x)) :=
          ((hc x hx).mono sphere_subset_closedBall)
        refine hu.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy using (hHs y hy).symm
  -- `v₁ = u - H`
  set v₁ : ℂ → ℝ := fun x => u x - H x with hv₁
  have hv₁b : ∀ x ∈ ball c r, v₁ =ᶠ[𝓝 x] fun y => u y - (h y).re := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp [hv₁, hHb y hy]
  have hv₁d : ContDiffOn ℝ 2 v₁ (ball c r) := by
    intro x hx
    have hux : ContDiffAt ℝ 2 u x := hd.contDiffAt (isOpen_ball.mem_nhds hx)
    exact ((hux.sub (hharm x hx).1).congr_of_eventuallyEq (hv₁b x hx)).contDiffWithinAt
  have hv₁Δ : ∀ x ∈ ball c r, Laplacian.laplacian v₁ x = Laplacian.laplacian u x := by
    intro x hx
    have hux : ContDiffAt ℝ 2 u x := hd.contDiffAt (isOpen_ball.mem_nhds hx)
    rw [(InnerProductSpace.laplacian_congr_nhds (hv₁b x hx)).eq_of_nhds,
      show (fun y => u y - (h y).re) = u - fun y => (h y).re from rfl,
      hux.laplacian_sub (hharm x hx).1, (hharm x hx).2.eq_of_nhds, Pi.zero_apply, sub_zero]
  have hv₁c : ContinuousOn v₁ (closedBall c r) := hc.sub hHc
  have hv₁s : ∀ x ∈ sphere c r, v₁ x = 0 := fun x hx => by simp [hv₁, hHs x hx]
  have hup := nonpos_of_laplacian_nonneg hv₁c hv₁d
    (fun x hx => (hv₁Δ x hx).symm ▸ hΔ0 x hx) (fun x hx => (hv₁s x hx).le)
  -- the barrier
  set q : ℂ → ℝ := fun x => C / 4 * (‖x - c‖ ^ 2 - r ^ 2) with hq
  have hn : ContDiff ℝ 2 (fun x : ℂ => ‖x - c‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hn' : ContDiff ℝ 2 (fun x : ℂ => ‖x - c‖ ^ 2 - r ^ 2) := hn.sub contDiff_const
  have hqd : ContDiff ℝ 2 q := contDiff_const.mul hn'
  have hqΔ : ∀ x, Laplacian.laplacian q x = C := by
    intro x
    rw [show q = (C / 4) • fun x : ℂ => ‖x - c‖ ^ 2 - r ^ 2 from rfl,
      InnerProductSpace.laplacian_smul _ hn'.contDiffAt,
      show (fun x : ℂ => ‖x - c‖ ^ 2 - r ^ 2) = (fun x : ℂ => ‖x - c‖ ^ 2) - fun _ => r ^ 2
        from rfl, hn.contDiffAt.laplacian_sub contDiffAt_const, laplacian_norm_sub_sq,
      InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero, smul_eq_mul]
    ring
  set v₂ : ℂ → ℝ := fun x => q x - v₁ x with hv₂
  have hv₂d : ContDiffOn ℝ 2 v₂ (ball c r) := hqd.contDiffOn.sub hv₁d
  have hv₂Δ : ∀ x ∈ ball c r, 0 ≤ Laplacian.laplacian v₂ x := by
    intro x hx
    have hv₁x : ContDiffAt ℝ 2 v₁ x := hv₁d.contDiffAt (isOpen_ball.mem_nhds hx)
    rw [show v₂ = q - v₁ from rfl, hqd.contDiffAt.laplacian_sub hv₁x, hqΔ, hv₁Δ x hx]
    linarith [hΔC x hx]
  have hv₂c : ContinuousOn v₂ (closedBall c r) := hqd.continuous.continuousOn.sub hv₁c
  have hv₂s : ∀ x ∈ sphere c r, v₂ x ≤ 0 := fun x hx => by
    simp [hv₂, hq, hv₁s x hx, mem_sphere_iff_norm.mp hx]
  have hlow := nonpos_of_laplacian_nonneg hv₂c hv₂d hv₂Δ hv₂s
  intro x hx
  have h1 := hup x (ball_subset_closedBall hx)
  have h2 := hlow x (ball_subset_closedBall hx)
  simp only [hv₁, hv₂, hq, hHb x hx] at h1 h2
  constructor <;> linarith

end AxlerZhengPaper.Analysis
