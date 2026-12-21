import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The Dirichlet problem on a disk

For a real function `f` continuous on the circle `sphere c r`, the Herglotz–Riesz integral
`h(w) = ⨍ ((ζ + (w - c)) / (ζ - (w - c))) f(ζ + c)` over `sphere 0 r` is holomorphic in the
open disk, and its real part, the Poisson integral of `f`, tends to `f ζ₀` as `w → ζ₀` for
every boundary point `ζ₀`. So `Re h` solves the Dirichlet problem with boundary values `f`.

The boundary limit is the approximate-identity property of the Poisson kernel: it is
nonnegative, has average one, and is uniformly small away from `ζ₀` when `w` is close
to `ζ₀`.
-/

noncomputable section
open Real Complex Metric Set Filter Topology

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: the Poisson kernel is nonnegative on the circle for a pole in the disk. -/
theorem poissonKernel_nonneg {r : ℝ} {w ζ : ℂ} (hw : w ∈ ball (0 : ℂ) r)
    (hζ : ζ ∈ sphere (0 : ℂ) r) : 0 ≤ poissonKernel 0 w ζ := by
  rw [poissonKernel_def]
  simp only [sub_zero]
  rw [mem_sphere_zero_iff_norm] at hζ
  rw [mem_ball_zero_iff] at hw
  apply div_nonneg _ (by positivity)
  rw [hζ]
  nlinarith [norm_nonneg w]

/-- INTERNAL: the Poisson kernel has average one. -/
theorem circleAverage_poissonKernel {r : ℝ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) :
    circleAverage (poissonKernel 0 w) 0 r = 1 := by
  have h : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => (1 : ℝ)) (closedBall 0 r) :=
    fun x _ => (analyticAt_const (v := (1 : ℂ))).harmonicAt_re
  have := h.circleAverage_poissonKernel_smul hw
  rwa [show (poissonKernel 0 w • fun _ : ℂ => (1 : ℝ)) = poissonKernel 0 w by
    ext; simp] at this

/-- INTERNAL: Off a neighbourhood of the boundary point `ζ₀`, the Poisson kernel is bounded
by `4 (r² - ‖w‖²) / δ²` when `‖w - ζ₀‖ < δ / 2`. -/
theorem poissonKernel_le_of_far {r δ : ℝ} {w ζ ζ₀ : ℂ} (hw : w ∈ ball (0 : ℂ) r)
    (hζ : ζ ∈ sphere (0 : ℂ) r) (hδ : 0 < δ) (hwζ₀ : ‖w - ζ₀‖ < δ / 2)
    (hζζ₀ : δ ≤ ‖ζ - ζ₀‖) :
    poissonKernel 0 w ζ ≤ 4 * (r ^ 2 - ‖w‖ ^ 2) / δ ^ 2 := by
  rw [poissonKernel_def]
  simp only [sub_zero]
  rw [mem_sphere_zero_iff_norm] at hζ
  rw [mem_ball_zero_iff] at hw
  have hd : δ / 2 ≤ ‖ζ - w‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub ζ w ζ₀
    linarith
  have hd2 : δ ^ 2 / 4 ≤ ‖ζ - w‖ ^ 2 := by nlinarith
  rw [hζ, div_le_div_iff₀ (by nlinarith) (by positivity)]
  have hnum : 0 ≤ r ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  nlinarith

/-- PAPER: Main Axler Zheng.tex:146-150
**Boundary values of the Poisson integral.** If `f` is continuous on the circle
`sphere 0 r`, its Poisson integral tends to `f ζ₀` at each boundary point `ζ₀`. -/
theorem tendsto_circleAverage_poissonKernel_smul {r : ℝ} {f : ℂ → ℝ}
    (hf : ContinuousOn f (sphere (0 : ℂ) r)) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ sphere (0 : ℂ) r) :
    Tendsto (fun w => circleAverage (poissonKernel 0 w • f) 0 r)
      (𝓝[ball (0 : ℂ) r] ζ₀) (𝓝 (f ζ₀)) := by
  have hr : 0 ≤ r := by
    have := mem_sphere_zero_iff_norm.mp hζ₀
    rw [← this]; exact norm_nonneg _
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hf
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousWithinAt_iff.mp (hf ζ₀ hζ₀) (ε / 2) (half_pos hε)
  -- `r² - ‖w‖²` is small for `w` near `ζ₀`
  have hcont : Continuous fun w : ℂ => r ^ 2 - ‖w‖ ^ 2 := by fun_prop
  have h0 : r ^ 2 - ‖ζ₀‖ ^ 2 = 0 := by rw [mem_sphere_zero_iff_norm.mp hζ₀]; ring
  set K := 8 * (M + 1) / δ ^ 2 with hK
  have hKpos : 0 < K := by
    have : 0 ≤ M := (norm_nonneg _).trans (hM ζ₀ hζ₀)
    positivity
  obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.mp hcont ζ₀ (ε / 2 / K) (by positivity)
  refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), fun w hw hwd => ?_⟩
  have hwη : dist w ζ₀ < η := hwd.trans_le (min_le_left _ _)
  have hwδ : ‖w - ζ₀‖ < δ / 2 := by
    rw [← dist_eq_norm]; exact hwd.trans_le (min_le_right _ _)
  have hsmall : r ^ 2 - ‖w‖ ^ 2 < ε / 2 / K := by
    have := hηc w hwη
    rw [Real.dist_eq, h0, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hnum : 0 ≤ r ^ 2 - ‖w‖ ^ 2 := by
    have := mem_ball_zero_iff.mp hw; nlinarith [norm_nonneg w]
  have hwS : w ∉ sphere (0 : ℂ) |r| := by
    rw [abs_of_nonneg hr]; intro h
    exact (ne_of_lt (mem_ball_zero_iff.mp hw)) (mem_sphere_zero_iff_norm.mp h)
  have hPc : ContinuousOn (poissonKernel 0 w) (sphere (0 : ℂ) |r|) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hwS)
  have hfc : ContinuousOn f (sphere (0 : ℂ) |r|) := by rwa [abs_of_nonneg hr]
  have hPi : CircleIntegrable (poissonKernel 0 w) 0 r := hPc.circleIntegrable'
  have hPfi : CircleIntegrable (poissonKernel 0 w • f) 0 r := (hPc.mul hfc).circleIntegrable'
  have hPci : CircleIntegrable (poissonKernel 0 w • fun _ => f ζ₀) 0 r :=
    (hPc.mul continuousOn_const).circleIntegrable'
  -- rewrite the difference as one Poisson integral
  have hdiff : circleAverage (poissonKernel 0 w • f) 0 r - f ζ₀ =
      circleAverage (fun ζ => poissonKernel 0 w ζ * (f ζ - f ζ₀)) 0 r := by
    have h1 : circleAverage (poissonKernel 0 w • fun _ => f ζ₀) 0 r = f ζ₀ := by
      have : (poissonKernel 0 w • fun _ => f ζ₀) = fun ζ => f ζ₀ • poissonKernel 0 w ζ := by
        ext ζ; simp [mul_comm]
      rw [this, circleAverage_fun_smul, circleAverage_poissonKernel hw, smul_eq_mul, mul_one]
    have key : circleAverage (fun ζ => poissonKernel 0 w ζ * (f ζ - f ζ₀)) 0 r =
        circleAverage (poissonKernel 0 w • f) 0 r -
          circleAverage (poissonKernel 0 w • fun _ => f ζ₀) 0 r := by
      rw [← circleAverage_sub hPfi hPci]
      congr 1; ext ζ; simp only [Pi.sub_apply, Pi.mul_apply, smul_eq_mul, mul_sub]
    rw [key, h1]
  rw [Real.dist_eq, hdiff]
  refine (abs_circleAverage_le_circleAverage_abs).trans_lt ?_
  -- pointwise domination on the circle
  have hbound : ∀ ζ ∈ sphere (0 : ℂ) |r|,
      (|fun ζ => poissonKernel 0 w ζ * (f ζ - f ζ₀)|) ζ ≤
        (fun ζ => ε / 2 * poissonKernel 0 w ζ + K * (r ^ 2 - ‖w‖ ^ 2)) ζ := by
    intro ζ hζ
    rw [abs_of_nonneg hr] at hζ
    have hP := poissonKernel_nonneg hw hζ
    simp only [Pi.abs_apply, abs_mul, abs_of_nonneg hP]
    by_cases hnear : dist ζ ζ₀ < δ
    · have := hfδ hζ hnear
      rw [Real.dist_eq] at this
      have : 0 ≤ K * (r ^ 2 - ‖w‖ ^ 2) := by positivity
      nlinarith
    · push Not at hnear
      rw [dist_eq_norm] at hnear
      have hPle := poissonKernel_le_of_far hw hζ hδ hwδ hnear
      have hfb : |f ζ - f ζ₀| ≤ 2 * (M + 1) := by
        have h1 := hM ζ hζ; have h2 := hM ζ₀ hζ₀
        rw [Real.norm_eq_abs] at h1 h2
        calc |f ζ - f ζ₀| ≤ |f ζ| + |f ζ₀| := abs_sub _ _
          _ ≤ 2 * (M + 1) := by linarith
      have hfn : 0 ≤ |f ζ - f ζ₀| := abs_nonneg _
      calc poissonKernel 0 w ζ * |f ζ - f ζ₀|
          ≤ (4 * (r ^ 2 - ‖w‖ ^ 2) / δ ^ 2) * (2 * (M + 1)) :=
            mul_le_mul hPle hfb hfn (by positivity)
        _ = K * (r ^ 2 - ‖w‖ ^ 2) := by rw [hK]; field_simp; ring
        _ ≤ ε / 2 * poissonKernel 0 w ζ + K * (r ^ 2 - ‖w‖ ^ 2) := by
            have : 0 ≤ ε / 2 * poissonKernel 0 w ζ := by positivity
            linarith
  have hai : CircleIntegrable (|fun ζ => poissonKernel 0 w ζ * (f ζ - f ζ₀)|) 0 r := by
    refine ContinuousOn.circleIntegrable' ?_
    exact (hPc.mul (hfc.sub continuousOn_const)).abs
  have hbi : CircleIntegrable (fun ζ => ε / 2 * poissonKernel 0 w ζ + K * (r ^ 2 - ‖w‖ ^ 2))
      0 r := ((continuousOn_const.mul hPc).add continuousOn_const).circleIntegrable'
  refine (circleAverage_mono hai hbi hbound).trans_lt ?_
  have hεP : CircleIntegrable (fun ζ => ε / 2 * poissonKernel 0 w ζ) 0 r :=
    (continuousOn_const.mul hPc).circleIntegrable'
  rw [circleAverage_fun_add hεP (circleIntegrable_const _ _ _), circleAverage_const,
    show (fun ζ => ε / 2 * poissonKernel 0 w ζ) = fun ζ => (ε / 2) • poissonKernel 0 w ζ
      from rfl, circleAverage_fun_smul, circleAverage_poissonKernel hw, smul_eq_mul, mul_one]
  have : K * (r ^ 2 - ‖w‖ ^ 2) < ε / 2 := by
    have := (lt_div_iff₀' hKpos).mp hsmall
    linarith
  linarith

end AxlerZhengPaper.Analysis
