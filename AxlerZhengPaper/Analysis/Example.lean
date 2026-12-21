import AxlerZhengPaper.Model.Theorem
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A non-vacuity check for `W₀`

The hypothesis `W₀ Q` of Theorem 1 is satisfiable: the weight

  `Q(z) = 1 / (1 - |z|²)`

(the manuscript's exponential power weight with `c = 2`, `α = 1`) is `C²` on the disk, has

  `ΔQ(z) = 4 (1 + |z|²) / (1 - |z|²)³ > 0`,

and the scale `ρ(z) = (1 - |z|²)^{3/2}` lies in `𝓛₀` with
`ρ/3 ≤ 1/√ΔQ ≤ ρ/2`. Here `Δ` is Mathlib's Laplacian `∂²ₓ + ∂²ᵧ`, as in `W₀`.

The Lipschitz bounds for `ρ` come from `|a³ - b³| ≤ |a² - b²| (a + b)` for `a, b > 0`
(with `a = √(1-|z|²)`), and `||z|² - |w|²| ≤ 2|z - w|` on the disk; near the circle
`a + b` is small, which gives the vanishing Lipschitz condition of `𝓛₀`.
-/

noncomputable section
open Real Complex Metric Set Filter Topology

namespace AxlerZhengPaper.Analysis.Example

/-- PAPER: Main Axler Zheng.tex:443-456
The example weight `Q(z) = 1 / (1 - |z|²)` (`c = 2`, `α = 1` in the manuscript). -/
def exampleWeight (z : ℂ) : ℝ := (1 - ‖z‖ ^ 2)⁻¹

/-- PAPER: Main Axler Zheng.tex:443-456
Points of `D` have norm `< 1`. -/
theorem norm_lt_one_of_mem_D {z : ℂ} (hz : z ∈ D) : ‖z‖ < 1 := by
  simpa [D, mem_ball_zero_iff] using hz

/-- PAPER: Main Axler Zheng.tex:443-456
`1 - |z|² > 0` on `D`. -/
theorem one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ D) : 0 < 1 - ‖z‖ ^ 2 := by
  have h := norm_lt_one_of_mem_D hz
  nlinarith [norm_nonneg z]

/-- PAPER: Main Axler Zheng.tex:443-456
`d/dt (1 - t)⁻¹ = (1 - t)⁻²`. -/
theorem hasDerivAt_one_sub_inv {t : ℝ} (ht : 1 - t ≠ 0) :
    HasDerivAt (fun s : ℝ => (1 - s)⁻¹) ((1 - t) ^ 2)⁻¹ t := by
  have h0 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' t)
  have h := HasDerivAt.inv h0 ht
  convert h using 1
  simp

/-- PAPER: Main Axler Zheng.tex:443-456
`d/dt (1 - t)⁻² = 2 (1 - t)⁻³`. -/
theorem hasDerivAt_one_sub_sq_inv {t : ℝ} (ht : 1 - t ≠ 0) :
    HasDerivAt (fun s : ℝ => ((1 - s) ^ 2)⁻¹) (2 * ((1 - t) ^ 3)⁻¹) t := by
  have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (2 * (1 - t) * (-1)) t := by
    have h0 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' t)
    have h2 := HasDerivAt.comp t (hasDerivAt_pow 2 (1 - t)) h0
    convert h2 using 1
    · funext s; rfl
    · norm_num
  have h := HasDerivAt.inv h1 (pow_ne_zero 2 ht)
  convert h using 1
  field_simp

/-- PAPER: Main Axler Zheng.tex:443-456
First derivative: `DQ(y) w = 2 ⟨y, w⟩ / (1 - |y|²)²`. -/
theorem hasFDerivAt_exampleWeight {y : ℂ} (hy : 1 - ‖y‖ ^ 2 ≠ 0) (w : ℂ) :
    HasFDerivAt exampleWeight (fderiv ℝ exampleWeight y) y ∧
      fderiv ℝ exampleWeight y w = ((1 - ‖y‖ ^ 2) ^ 2)⁻¹ * (2 * inner ℝ y w) := by
  have hN := (hasFDerivAt_id (𝕜 := ℝ) y).norm_sq
  have h := (hasDerivAt_one_sub_inv hy).comp_hasFDerivAt y hN
  refine ⟨h.differentiableAt.hasFDerivAt, ?_⟩
  rw [show exampleWeight = (fun s : ℝ => (1 - s)⁻¹) ∘ fun x : ℂ => ‖id x‖ ^ 2 from rfl,
    h.fderiv]
  simp
  left; ring

/-- PAPER: Main Axler Zheng.tex:443-456
Second derivative: `D²Q(x)(v, w) = 8⟨x,v⟩⟨x,w⟩/(1-|x|²)³ + 2⟨v,w⟩/(1-|x|²)²`. -/
theorem fderiv_fderiv_exampleWeight {x : ℂ} (hx : x ∈ D) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ exampleWeight) x v w =
      8 * ((1 - ‖x‖ ^ 2) ^ 3)⁻¹ * inner ℝ x v * inner ℝ x w +
        2 * ((1 - ‖x‖ ^ 2) ^ 2)⁻¹ * inner ℝ v w := by
  have hQ : ContDiffOn ℝ 2 exampleWeight D :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn.inv
      (fun _ hz => (one_sub_norm_sq_pos hz).ne')
  have hDo : IsOpen D := isOpen_ball
  have hxQ : ContDiffAt ℝ 2 exampleWeight x := hQ.contDiffAt (hDo.mem_nhds hx)
  have h1 : HasFDerivAt (fderiv ℝ exampleWeight) (fderiv ℝ (fderiv ℝ exampleWeight) x) x :=
    ((hxQ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := h1.clm_apply (hasFDerivAt_const w x)
  -- the explicit derivative of `y ↦ DQ(y) w`
  have ht : 1 - ‖x‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos hx).ne'
  have hN := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  have hA := (hasDerivAt_one_sub_sq_inv ht).comp_hasFDerivAt x hN
  have hB := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const w x)).const_mul (2 : ℝ)
  have hG := hA.mul hB
  have hev : (fun y => fderiv ℝ exampleWeight y w) =ᶠ[𝓝 x]
      fun y => ((fun s : ℝ => ((1 - s) ^ 2)⁻¹) ∘ fun x : ℂ => ‖id x‖ ^ 2) y *
        (2 * inner ℝ (id y) w) := by
    filter_upwards [hDo.mem_nhds hx] with y hy
    rw [(hasFDerivAt_exampleWeight (one_sub_norm_sq_pos hy).ne' w).2]
    simp
  have h3 := hG.congr_of_eventuallyEq hev
  have := congrArg (fun L => L v) (h2.unique h3)
  rw [show fderiv ℝ (fderiv ℝ exampleWeight) x v w =
    ((fderiv ℝ (fderiv ℝ exampleWeight) x).flip w) v from rfl]
  simp at this ⊢
  rw [this]
  ring

/-- PAPER: Main Axler Zheng.tex:443-456
`ΔQ(z) = 4 (1 + |z|²) / (1 - |z|²)³` (manuscript's formula with `c = 2`, `α = 1`). -/
theorem laplacian_exampleWeight {x : ℂ} (hx : x ∈ D) :
    Laplacian.laplacian exampleWeight x = 4 * (1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2) ^ 3 := by
  have ht : 1 - ‖x‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos hx).ne'
  have hn : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  simp [fderiv_fderiv_exampleWeight hx]
  rw [hn] at ht ⊢
  field_simp
  ring

/-- PAPER: Main Axler Zheng.tex:443-456
`Q ∈ C²(D)`. -/
theorem contDiffOn_exampleWeight : ContDiffOn ℝ 2 exampleWeight D :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn.inv
    (fun _ hz => (one_sub_norm_sq_pos hz).ne')

/-- PAPER: Main Axler Zheng.tex:443-456
The admissible scale `ρ(z) = (1 - |z|²)^{3/2}`, written as `(√(1 - |z|²))³`. -/
def exampleScale (z : D) : ℝ := Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) ^ 3

/-- PAPER: Main Axler Zheng.tex:443-456
`√(1 - |z|²) > 0` on `D`. -/
theorem sqrt_one_sub_norm_sq_pos (z : D) : 0 < Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) :=
  Real.sqrt_pos.2 (one_sub_norm_sq_pos z.2)

/-- PAPER: Main Axler Zheng.tex:443-456
`√(1 - |z|²) ≤ 1`. -/
theorem sqrt_one_sub_norm_sq_le_one (z : D) : Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) ≤ 1 := by
  rw [Real.sqrt_le_one]; nlinarith [sq_nonneg ‖(z : ℂ)‖]

/-- PAPER: Main Axler Zheng.tex:443-456
`ρ > 0`. -/
theorem exampleScale_pos (z : D) : 0 < exampleScale z :=
  pow_pos (sqrt_one_sub_norm_sq_pos z) 3

/-- PAPER: Main Axler Zheng.tex:443-456
For `a, b > 0`: if `|a² - b²| ≤ d` then `|a³ - b³| ≤ d (a + b)`. -/
theorem abs_cube_sub_cube_le {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : |a ^ 2 - b ^ 2| ≤ d) : |a ^ 3 - b ^ 3| ≤ d * (a + b) := by
  have h1 : |a ^ 3 - b ^ 3| = |a - b| * (a ^ 2 + a * b + b ^ 2) := by
    rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < a ^ 2 + a * b + b ^ 2)]
  have h2 : |a - b| * (a + b) ≤ d := by
    rw [← abs_of_pos (add_pos ha hb), ← abs_mul,
      show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]
    exact hd
  rw [h1]
  calc |a - b| * (a ^ 2 + a * b + b ^ 2) ≤ |a - b| * ((a + b) * (a + b)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_pos ha hb]) (abs_nonneg _)
    _ = (|a - b| * (a + b)) * (a + b) := by ring
    _ ≤ d * (a + b) := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- PAPER: Main Axler Zheng.tex:443-456
`||z|² - |w|²| ≤ 2|z - w|` for `|z|, |w| ≤ 1`. -/
theorem abs_norm_sq_sub_norm_sq_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * ‖z - w‖ := by
  rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) by ring, abs_mul]
  calc |‖z‖ - ‖w‖| * |‖z‖ + ‖w‖| ≤ ‖z - w‖ * 2 :=
        mul_le_mul (abs_norm_sub_norm_le z w)
          (by rw [abs_of_nonneg (by positivity)]; linarith) (abs_nonneg _) (norm_nonneg _)
    _ = 2 * ‖z - w‖ := by ring

/-- PAPER: Main Axler Zheng.tex:443-456
`|ρ(z) - ρ(w)| ≤ 2|z - w| (√(1-|z|²) + √(1-|w|²))`. -/
theorem abs_exampleScale_sub_le (z w : D) :
    |exampleScale z - exampleScale w| ≤
      2 * ‖z.val - w.val‖ *
        (Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) + Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2)) := by
  apply abs_cube_sub_cube_le (sqrt_one_sub_norm_sq_pos z) (sqrt_one_sub_norm_sq_pos w)
  rw [Real.sq_sqrt (one_sub_norm_sq_pos z.2).le, Real.sq_sqrt (one_sub_norm_sq_pos w.2).le,
    show 1 - ‖(z : ℂ)‖ ^ 2 - (1 - ‖(w : ℂ)‖ ^ 2) = ‖(w : ℂ)‖ ^ 2 - ‖(z : ℂ)‖ ^ 2 by ring,
    norm_sub_rev]
  exact abs_norm_sq_sub_norm_sq_le (norm_lt_one_of_mem_D w.2).le (norm_lt_one_of_mem_D z.2).le

/-- PAPER: Main Axler Zheng.tex:443-456
If `|z| > √(1 - δ²)` then `√(1 - |z|²) < δ`. -/
theorem sqrt_one_sub_norm_sq_lt {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {z : ℂ}
    (hz : Real.sqrt (1 - δ ^ 2) < ‖z‖) : Real.sqrt (1 - ‖z‖ ^ 2) < δ := by
  rw [Real.sqrt_lt' hδ]
  have h0 : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have hs := Real.sq_sqrt h0
  nlinarith [Real.sqrt_nonneg (1 - δ ^ 2)]

/-- PAPER: Main Axler Zheng.tex:443-456
`√(1 - δ²) < 1` for `δ > 0`. -/
theorem sqrt_one_sub_sq_lt_one {δ : ℝ} (hδ : 0 < δ) : Real.sqrt (1 - δ ^ 2) < 1 := by
  rw [Real.sqrt_lt' one_pos]; nlinarith

/-- PAPER: Main Axler Zheng.tex:443-456
`{z ∈ D : |z| ≤ r}` is compact for `r < 1`. -/
theorem isCompact_norm_le {r : ℝ} (hr : r < 1) : IsCompact {z : D | ‖(z : ℂ)‖ ≤ r} := by
  rw [Subtype.isCompact_iff]
  convert isCompact_closedBall (0 : ℂ) r using 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hz
  · intro hx
    exact ⟨⟨x, by simpa [D, mem_ball_zero_iff] using hx.trans_lt hr⟩, hx, rfl⟩

/-- PAPER: Main Axler Zheng.tex:443-456
`ρ(z) = (1 - |z|²)^{3/2}` belongs to `𝓛₀`: Lipschitz with constant 4, vanishing at the
boundary, with Lipschitz constant `≤ ε` outside `{|z| ≤ √(1 - δ²)}`, `δ = min(ε/4, 1/2)`. -/
theorem exampleScale_L₀ : L₀ exampleScale := by
  refine ⟨⟨4, by norm_num, fun z w => ?_⟩, fun ε hε => ?_, fun ε hε => ?_⟩
  · have h := abs_exampleScale_sub_le z w
    have := sqrt_one_sub_norm_sq_le_one z
    have := sqrt_one_sub_norm_sq_le_one w
    nlinarith [norm_nonneg (z.val - w.val)]
  · set δ := min (ε / 2) (1 / 2) with hδdef
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨Real.sqrt (1 - δ ^ 2), Real.sqrt_pos.2 (by nlinarith [min_le_right (ε / 2) (1 / 2)]),
      sqrt_one_sub_sq_lt_one hδ, fun z hz => ?_⟩
    have ha := sqrt_one_sub_norm_sq_lt hδ hδ1 hz
    rw [Real.norm_eq_abs, abs_of_pos (exampleScale_pos z)]
    calc exampleScale z ≤ Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) :=
          pow_le_of_le_one (Real.sqrt_nonneg _) (sqrt_one_sub_norm_sq_le_one z) (by norm_num)
      _ < δ := ha
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := by linarith
  · set δ := min (ε / 4) (1 / 2) with hδdef
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδε : δ ≤ ε / 4 := min_le_left _ _
    refine ⟨{z : D | ‖(z : ℂ)‖ ≤ Real.sqrt (1 - δ ^ 2)},
      isCompact_norm_le (sqrt_one_sub_sq_lt_one hδ), fun z w hz hw => ?_⟩
    simp only [Set.mem_ofPred_eq, not_le] at hz hw
    have ha := sqrt_one_sub_norm_sq_lt hδ hδ1 hz
    have hb := sqrt_one_sub_norm_sq_lt hδ hδ1 hw
    have h := abs_exampleScale_sub_le z w
    nlinarith [norm_nonneg (z.val - w.val)]

/-- PAPER: Main Axler Zheng.tex:443-456
`1/√ΔQ(z) = ρ(z) / (2√(1 + |z|²))`. -/
theorem one_div_sqrt_laplacian_exampleWeight (z : D) :
    1 / Real.sqrt (Laplacian.laplacian exampleWeight z.val) =
      exampleScale z / (2 * Real.sqrt (1 + ‖(z : ℂ)‖ ^ 2)) := by
  rw [laplacian_exampleWeight z.2]
  have hu := one_sub_norm_sq_pos z.2
  have ha := sqrt_one_sub_norm_sq_pos z
  have h : 4 * (1 + ‖(z : ℂ)‖ ^ 2) / (1 - ‖(z : ℂ)‖ ^ 2) ^ 3 =
      (2 * Real.sqrt (1 + ‖(z : ℂ)‖ ^ 2) / exampleScale z) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), exampleScale, ← pow_mul,
      show Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) ^ (3 * 2) =
        (Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) ^ 2) ^ 3 by ring, Real.sq_sqrt hu.le]
    ring
  rw [h, Real.sqrt_sq (by have := exampleScale_pos z; positivity), one_div_div]

/-- PAPER: Main Axler Zheng.tex:443-456 (with 54-62: the class `W₀` of Theorem 1 is nonempty)
The weight `Q(z) = 1/(1-|z|²)` satisfies `W₀`, with the admissible scale
`ρ(z) = (1-|z|²)^{3/2}` and constants `c = 1/3`, `C = 1/2`. -/
theorem exampleWeight_W₀ : W₀ exampleWeight := by
  refine ⟨contDiffOn_exampleWeight, fun z hz => ?_, exampleScale, exampleScale_pos,
    exampleScale_L₀, 1 / 3, 1 / 2, by norm_num, by norm_num, fun z => ?_⟩
  · rw [laplacian_exampleWeight hz]
    have := one_sub_norm_sq_pos hz
    positivity
  · rw [one_div_sqrt_laplacian_exampleWeight]
    have hρ := exampleScale_pos z
    have hu1 : ‖(z : ℂ)‖ ^ 2 ≤ 1 := (one_sub_norm_sq_pos z.2).le |> fun h => by linarith
    have hs1 : 1 ≤ Real.sqrt (1 + ‖(z : ℂ)‖ ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖(z : ℂ)‖])
    have hs2 : Real.sqrt (1 + ‖(z : ℂ)‖ ^ 2) ≤ 3 / 2 := by
      calc Real.sqrt (1 + ‖(z : ℂ)‖ ^ 2) ≤ Real.sqrt ((3 / 2) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    constructor
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- PAPER: Main Axler Zheng.tex:38-45, 443-456
Theorem 1 for the explicit weight `Q(z) = 1/(1-|z|²)`: its hypotheses are satisfiable, with
`Prior` empty (`⟨⟩`). -/
theorem thm_main_exampleWeight (S : H exampleWeight →L[ℂ] H exampleWeight)
    (hS : T_alg exampleWeight S) :
    IsCompactOperator S ↔ BoundaryZero (Berezin exampleWeight S) :=
  thm_main ⟨⟩ exampleWeight exampleWeight_W₀ S hS

end AxlerZhengPaper.Analysis.Example
