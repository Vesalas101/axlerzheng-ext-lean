import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Uniqueness on the conjugated diagonal

A holomorphic function `G` on the bidisk `D(0,L)²` with `G(u, conj u) = 0` for all `|u| < L`
vanishes identically. Put `H(s,t) = G(s + i t, s - i t)`, which vanishes for real `s, t`.
The one-variable identity theorem, first in `s` and then in `t`, gives `H = 0` near the
origin, so `G = 0` on `D(0, L/4)²`. Continuing along slices gives `G = 0` on the bidisk.
-/

noncomputable section
open Metric Filter Topology ComplexConjugate

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: A holomorphic function on `ball 0 r` vanishing on the real interval `(-r, r)`
vanishes on the disk. TEXLINE: Main Axler Zheng.tex:199-209 -/
theorem eqOn_zero_of_eq_zero_real {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (h0 : ∀ x : ℝ, |x| < r → f x = 0) :
    ∀ z ∈ ball (0 : ℂ) r, f z = 0 := by
  have ha : AnalyticOnNhd ℂ f (ball 0 r) := hf.analyticOnNhd isOpen_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    set x : ℕ → ℂ := fun n => ((r / ((n : ℝ) + 2) : ℝ) : ℂ) with hx
    have hpos : ∀ n : ℕ, 0 < r / ((n : ℝ) + 2) := fun n => by positivity
    have hlt : ∀ n : ℕ, r / ((n : ℝ) + 2) < r := fun n => by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hlim0 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact h1.const_div_atTop r
    have hlim : Tendsto x atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h := (Complex.continuous_ofReal.tendsto 0).comp hlim0
        rw [Complex.ofReal_zero] at h
        exact h
      · simp only [hx, Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        exact (hpos n).ne'
    refine hlim.frequently (Frequently.of_forall fun n => ?_)
    exact h0 _ (by rw [abs_of_pos (hpos n)]; exact hlt n)
  intro w hw
  exact ha.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 r).isPreconnected
    (mem_ball_self hr) hfreq hw

/-- INTERNAL: one-variable identity theorem from vanishing near `0`. -/
theorem eqOn_zero_of_eventually {f : ℂ → ℂ} {L : ℝ} (hL : 0 < L)
    (hf : DifferentiableOn ℂ f (ball 0 L)) (h0 : f =ᶠ[𝓝 0] 0) :
    ∀ z ∈ ball (0 : ℂ) L, f z = 0 := fun _ hz =>
  (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball 0 L).isPreconnected (mem_ball_self hL) h0 hz

/-- PAPER: Main Axler Zheng.tex:199-209
**Uniqueness on the conjugated diagonal.** A holomorphic function on the bidisk
`ball 0 L ×ˢ ball 0 L` that vanishes at every `(u, conj u)` vanishes on the bidisk. -/
theorem eqOn_zero_of_conj_diagonal {L : ℝ} {G : ℂ × ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 L ×ˢ ball 0 L))
    (hd : ∀ u ∈ ball (0 : ℂ) L, G (u, conj u) = 0) :
    ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) L, G p = 0 := by
  rintro ⟨u₀, v₀⟩ ⟨hu₀, hv₀⟩
  have hL : 0 < L := by
    have := mem_ball_zero_iff.mp hu₀; linarith [norm_nonneg u₀]
  set r := L / 2 with hr
  have hr0 : 0 < r := by positivity
  -- `s ± i t` stays in `ball 0 L` for `s, t ∈ ball 0 r`
  have hmem : ∀ s t : ℂ, ‖s‖ < r → ‖t‖ < r →
      (s + Complex.I * t, s - Complex.I * t) ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) L := by
    intro s t hs ht
    have hIt : ‖Complex.I * t‖ = ‖t‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    constructor
    · rw [mem_ball_zero_iff]
      calc ‖s + Complex.I * t‖ ≤ ‖s‖ + ‖Complex.I * t‖ := norm_add_le _ _
        _ < L := by rw [hIt]; linarith
    · rw [mem_ball_zero_iff]
      calc ‖s - Complex.I * t‖ ≤ ‖s‖ + ‖Complex.I * t‖ := norm_sub_le _ _
        _ < L := by rw [hIt]; linarith
  have hHs : ∀ t : ℂ, ‖t‖ < r →
      DifferentiableOn ℂ (fun s => G (s + Complex.I * t, s - Complex.I * t)) (ball 0 r) := by
    intro t ht
    refine hG.comp (by fun_prop) fun s hs => hmem s t (mem_ball_zero_iff.mp hs) ht
  have hHt : ∀ s : ℂ, ‖s‖ < r →
      DifferentiableOn ℂ (fun t => G (s + Complex.I * t, s - Complex.I * t)) (ball 0 r) := by
    intro s hs
    refine hG.comp (by fun_prop) fun t ht => hmem s t hs (mem_ball_zero_iff.mp ht)
  -- `H(s, t) = 0` for real `s, t`
  have hreal : ∀ x y : ℝ, |x| < r → |y| < r →
      G ((x : ℂ) + Complex.I * y, (x : ℂ) - Complex.I * y) = 0 := by
    intro x y hx hy
    have hu : (x : ℂ) + Complex.I * y ∈ ball (0 : ℂ) L :=
      (hmem x y (by simpa using hx) (by simpa using hy)).1
    have hc : conj ((x : ℂ) + Complex.I * y) = (x : ℂ) - Complex.I * y := by
      apply Complex.ext <;> simp
    rw [← hc]; exact hd _ hu
  -- first in `s`, for real `t`
  have hstep1 : ∀ y : ℝ, |y| < r → ∀ s ∈ ball (0 : ℂ) r,
      G (s + Complex.I * y, s - Complex.I * y) = 0 := fun y hy =>
    eqOn_zero_of_eq_zero_real hr0 (hHs y (by simpa using hy)) fun x hx => hreal x y hx hy
  -- then in `t`
  have hstep2 : ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r,
      G (s + Complex.I * t, s - Complex.I * t) = 0 := fun s hs =>
    eqOn_zero_of_eq_zero_real hr0 (hHt s (mem_ball_zero_iff.mp hs)) fun y hy =>
      hstep1 y hy s hs
  -- invert `s = (u + v)/2`, `t = (u - v)/(2 i)`
  have hsmall : ∀ u v : ℂ, ‖u‖ < r / 2 → ‖v‖ < r / 2 → G (u, v) = 0 := by
    intro u v hu hv
    set s := (u + v) / 2
    set t := (u - v) / (2 * Complex.I)
    have hs : ‖s‖ < r := by
      calc ‖s‖ ≤ (‖u‖ + ‖v‖) / 2 := by
            simp only [s, norm_div, Complex.norm_two]; gcongr; exact norm_add_le _ _
        _ < r := by linarith
    have ht : ‖t‖ < r := by
      calc ‖t‖ ≤ (‖u‖ + ‖v‖) / 2 := by
            simp only [t, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
            gcongr; exact norm_sub_le _ _
        _ < r := by linarith
    have h1 : s + Complex.I * t = u := by
      simp only [s, t]; field_simp; ring
    have h2 : s - Complex.I * t = v := by
      simp only [s, t]; field_simp; ring
    have := hstep2 s (mem_ball_zero_iff.mpr hs) t (mem_ball_zero_iff.mpr ht)
    rwa [h1, h2] at this
  have hr4 : 0 < r / 2 := by positivity
  -- continue along slices: first in `v`, then in `u`
  have hv : ∀ u : ℂ, ‖u‖ < r / 2 → ∀ v ∈ ball (0 : ℂ) L, G (u, v) = 0 := by
    intro u hu
    refine eqOn_zero_of_eventually hL
      (hG.comp (by fun_prop) fun v hv => ⟨?_, hv⟩) ?_
    · rw [mem_ball_zero_iff]; linarith
    · filter_upwards [ball_mem_nhds (0 : ℂ) hr4] with v hv
      exact hsmall u v hu (mem_ball_zero_iff.mp hv)
  refine eqOn_zero_of_eventually (f := fun u => G (u, v₀)) hL
    (hG.comp (f := fun u : ℂ => (u, v₀)) (by fun_prop) fun u hu => ⟨hu, hv₀⟩) ?_ u₀ hu₀
  filter_upwards [ball_mem_nhds (0 : ℂ) hr4] with u hu
  exact hv u (mem_ball_zero_iff.mp hu) v₀ hv₀

end AxlerZhengPaper.Analysis
