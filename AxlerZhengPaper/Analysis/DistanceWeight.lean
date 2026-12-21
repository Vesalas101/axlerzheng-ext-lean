import AxlerZhengPaper.Analysis.ChainDistance
import AxlerZhengPaper.Analysis.LemmaAScale
import AxlerZhengPaper.Analysis.BergmanPointwiseBound
import AxlerZhengPaper.Analysis.WeakDbarLipschitz

/-!
# The scale distance on the disk and the distance weight

For an admissible scale `ρ ∈ 𝓛₀` on the disk, `chainDist ρ` (`Analysis/ChainDistance.lean`) is
the scale distance `d_ρ`. This file proves the facts about it that the
proofs of (6) and (7) use:

* the growth bound (G): for every rate `σ > 0` and exponent `M > 0`,
  `exp(−σ d_ρ(x, e)) ≤ C (ρ(e)/|x − e|)^M` (`exp_neg_chainDist_le`);
* small disks `closedBall a (δ ρ(a))` with `δ L ≤ 1/2` lie in the disk, carry comparable scales
  and have bounded `d_ρ`-diameter (`closedBall_scale_subset`, `scale_comparable`,
  `chainDist_le_of_near`);
* the distance weight `ψ = ε min(d_ρ(·, a), N)` is bounded, locally Lipschitz, and
  `|ψ_z| ≤ 2ε/ρ` on the disk (`abs_distWeight_le`, `distWeight_locallyLipschitzOn`,
  `norm_dz_distWeight_le`).
-/

noncomputable section
open Metric ChainDist Complex
open scoped NNReal Topology

namespace AxlerZhengPaper.Analysis

theorem dist_D (z w : D) : dist z w = ‖z.val - w.val‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

/-! ### (G): exponential decay of `d_ρ` beats every power -/

/-- PAPER: Main Axler Zheng.tex:87-96 (the growth bound (G))
**(G).** For an admissible scale, `exp(−σ d_ρ(x, e)) ≤ C (ρ(e)/|x − e|)^M` for all distinct
points, for every rate `σ > 0` and every real exponent `M > 0`. -/
theorem exp_neg_chainDist_le {ρ : D → ℝ} (hpos : ∀ z, 0 < ρ z) (hl : L₀ ρ) {σ M : ℝ}
    (hσ : 0 < σ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x e : D, x ≠ e →
      Real.exp (-(σ * chainDist ρ x e)) ≤ C * (ρ e / ‖x.val - e.val‖) ^ M := by
  set ε := σ / M with hεdef
  have hε : 0 < ε := div_pos hσ hM
  obtain ⟨E, hE, hEl⟩ := hl.2.2 ε hε
  obtain ⟨r, hr0, hr1, hrE⟩ := exists_norm_le_of_isCompact hE
  set η := (1 - r) / 2 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  have hη1 : η ≤ 1 / 2 := by rw [hηdef]; linarith
  -- the compact interior region and the minimum of `ρ` there
  set Ks : Set D := {z | ‖z.val‖ ≤ 1 - η} with hKs
  have hKc : IsCompact Ks := by
    rw [Subtype.isCompact_iff]
    convert isCompact_closedBall (0 : ℂ) (1 - η) using 1
    ext w
    simp only [Set.mem_image, mem_closedBall, dist_zero_right, hKs, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hw
      refine ⟨⟨w, ?_⟩, hw, rfl⟩
      simp only [D, mem_ball, dist_zero_right]
      linarith
  have hKne : Ks.Nonempty := ⟨⟨0, by simp [D]⟩, by simp [hKs]; linarith⟩
  obtain ⟨z₀, -, hz₀⟩ := hKc.exists_isMinOn hKne (scaleContinuous hl).continuousOn
  set m := ρ z₀ with hm
  have hm0 : 0 < m := hpos z₀
  set C₁ := (2 / (ε * η)) ^ M
  set C₂ := (2 / m) ^ M
  refine ⟨max C₁ C₂, by positivity, fun x e hxe => ?_⟩
  set t := ‖x.val - e.val‖ with ht
  have ht0 : 0 < t := by
    rw [ht, norm_pos_iff, sub_ne_zero]
    exact fun h => hxe (Subtype.ext h)
  have ht2 : t ≤ 2 := by
    have := norm_sub_le x.val e.val
    linarith [norm_lt_one_of_D x, norm_lt_one_of_D e]
  have hρe := hpos e
  have hdist0 := chainDist_nonneg hpos x e
  have hpow : 0 ≤ (ρ e / t) ^ M := by positivity
  rcases le_or_gt ‖e.val‖ (1 - η) with he | he
  · -- interior: `ρ(e) ≥ m`
    have hme : m ≤ ρ e := hz₀ he
    have h1 : Real.exp (-(σ * chainDist ρ x e)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    have h2 : 1 ≤ C₂ * (ρ e / t) ^ M := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.one_le_rpow ?_ hM.le
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow))
  · -- near the boundary: the logarithmic lower bound
    have heE : e ∉ E := fun h => by have := hrE e h; linarith
    have hloc : ∀ y : D, dist y e < η → ρ y ≤ ρ e + ε * dist y e := by
      intro y hy
      rw [dist_D] at hy ⊢
      have hyE : y ∉ E := fun h => by
        have h1 := hrE y h
        have h2 := norm_sub_norm_le e.val y.val
        rw [norm_sub_rev] at h2
        linarith
      have := hEl y e hyE heE
      linarith [le_abs_self (ρ y - ρ e)]
    have hlog := log_le_chainDist hpos hε hη.le hloc x
    rw [dist_D] at hlog
    set s := min t η with hs
    have hs0 : 0 < s := lt_min ht0 hη
    set p := 1 + ε * s / ρ e with hp
    have hp0 : 0 < p := by positivity
    -- `exp(−σ d) ≤ p^(−M)`
    have h1 : Real.exp (-(σ * chainDist ρ x e)) ≤ (p ^ M)⁻¹ := by
      have hσε : σ = M * ε := by rw [hεdef]; field_simp
      have : M * Real.log p ≤ σ * chainDist ρ x e := by
        rw [hσε, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hM.le
        rw [div_le_iff₀ hε] at hlog
        linarith
      rw [← Real.rpow_neg hp0.le, Real.rpow_def_of_pos hp0]
      exact Real.exp_le_exp.2 (by linarith)
    -- `p⁻¹ ≤ (2/(εη)) (ρ(e)/t)`
    have h2 : p⁻¹ ≤ 2 / (ε * η) * (ρ e / t) := by
      have hηt : η * t ≤ 2 * s := by
        rcases le_total t η with h | h
        · rw [hs, min_eq_left h]; nlinarith
        · rw [hs, min_eq_right h]; nlinarith
      have hps : ε * s / ρ e ≤ p := by rw [hp]; linarith
      calc p⁻¹ ≤ (ε * s / ρ e)⁻¹ := inv_anti₀ (by positivity) hps
        _ = ρ e / (ε * s) := by rw [inv_div]
        _ ≤ 2 / (ε * η) * (ρ e / t) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have : ρ e * (ε * η * t) ≤ 2 * ρ e * (ε * s) := by
            have := mul_le_mul_of_nonneg_left hηt (mul_nonneg hρe.le hε.le)
            nlinarith
          linarith
    have h3 : (p ^ M)⁻¹ ≤ C₁ * (ρ e / t) ^ M := by
      rw [← Real.inv_rpow hp0.le, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h2 hM.le
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow))

/-! ### Small disks -/

variable {ρ : D → ℝ} {L : ℝ}

/-- PAPER: Main Axler Zheng.tex:83-96 (the small disks are relatively compact)
For `δ L ≤ 1/2`, the closed disk of radius `δ ρ(a)` lies in the unit disk. -/
theorem closedBall_scale_subset (hpos : ∀ z, 0 < ρ z)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hb : BoundaryZero ρ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδL : δ * L ≤ 1 / 2) (a : D) :
    closedBall a.val (δ * ρ a) ⊆ D := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have h1 := scale_le_lip_mul_dist hlip hb a
  have ha := norm_lt_one_of_D a
  have h2 : δ * ρ a ≤ (1 - ‖a.val‖) / 2 := by
    have := mul_le_mul_of_nonneg_left h1 hδ
    have h3 : δ * (L * (1 - ‖a.val‖)) = δ * L * (1 - ‖a.val‖) := by ring
    nlinarith
  have : ‖w‖ ≤ ‖a.val‖ + ‖w - a.val‖ := by
    have := norm_add_le a.val (w - a.val); rwa [add_sub_cancel] at this
  simp only [D, mem_ball, dist_zero_right]
  linarith [hpos a]

/-- PAPER: Main Axler Zheng.tex:83-96 (`ρ ≍ t` on the small disks)
On the disk of radius `δ ρ(a)`, `δ L ≤ 1/2`, the scale lies between `ρ(a)/2` and `2ρ(a)`. -/
theorem scale_comparable (hpos : ∀ z, 0 < ρ z)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδL : δ * L ≤ 1 / 2) {a z : D} (hz : ‖z.val - a.val‖ ≤ δ * ρ a) :
    ρ a / 2 ≤ ρ z ∧ ρ z ≤ 2 * ρ a := by
  have h := hlip z a
  have : L * ‖z.val - a.val‖ ≤ ρ a / 2 := by
    have := mul_le_mul_of_nonneg_left hz hL
    have ha := hpos a
    nlinarith
  rw [abs_le] at h
  constructor <;> linarith [hpos a]

/-- PAPER: Main Axler Zheng.tex:83-96 (`d_ρ` is bounded on the small disks)
On the disk of radius `δ ρ(a)`, `δ L ≤ 1/2`, the distance to the centre is at most `2δ`, in both
directions. -/
theorem chainDist_le_of_near (hpos : ∀ z, 0 < ρ z)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδL : δ * L ≤ 1 / 2) {a z : D} (hz : ‖z.val - a.val‖ ≤ δ * ρ a) :
    chainDist ρ z a ≤ 2 * δ ∧ chainDist ρ a z ≤ 2 * δ := by
  obtain ⟨h1, -⟩ := scale_comparable hpos hlip hL hδ hδL hz
  have ha := hpos a
  have hstep : step ρ z a ≤ 2 * δ := by
    rw [step, dist_D, div_le_iff₀ (lt_min (hpos z) ha)]
    have : ρ a / 2 ≤ min (ρ z) (ρ a) := le_min h1 (by linarith)
    nlinarith
  exact ⟨(chainDist_le_step hpos z a).trans hstep,
    (chainDist_le_step hpos a z).trans (step_comm a z ▸ hstep)⟩

/-! ### The distance weight -/

open scoped Classical in
/-- PAPER: Main Axler Zheng.tex:87-96 (`ψ = ε₀ min(d_ρ(a, ·), N)`)
The distance weight `ψ = ε min(d_ρ(·, a), N)` on the disk, extended by zero. -/
def distWeight (ρ : D → ℝ) (a : D) (ε N : ℝ) (z : ℂ) : ℝ :=
  if h : z ∈ D then ε * min (chainDist ρ ⟨z, h⟩ a) N else 0

theorem distWeight_of_mem {a : D} {ε N : ℝ} (z : D) :
    distWeight ρ a ε N z.val = ε * min (chainDist ρ z a) N := by
  simp [distWeight, z.2]

theorem abs_distWeight_le (hpos : ∀ z, 0 < ρ z) {a : D} {ε N : ℝ} (hε : 0 ≤ ε) (hN : 0 ≤ N)
    (z : ℂ) : |distWeight ρ a ε N z| ≤ ε * N := by
  unfold distWeight
  by_cases h : z ∈ D
  · rw [dif_pos h]
    rw [abs_of_nonneg (mul_nonneg hε (le_min (chainDist_nonneg hpos _ _) hN))]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hε
  · rw [dif_neg h]; simp only [abs_zero]; positivity

/-- Near `z₀`, inside the ball of radius `ρ(z₀)/(2L)`, the disk contains the ball and the scale
exceeds `ρ(z₀)/2`. -/
theorem ball_scale_near (hpos : ∀ z, 0 < ρ z)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 < L) (hb : BoundaryZero ρ)
    (z₀ : D) :
    ball z₀.val (ρ z₀ / (2 * L)) ⊆ D ∧
      ∀ z : D, z.val ∈ ball z₀.val (ρ z₀ / (2 * L)) → ρ z₀ / 2 ≤ ρ z := by
  have h1 := scale_le_lip_mul_dist hlip hb z₀
  have hz₀ := norm_lt_one_of_D z₀
  have hr : ρ z₀ / (2 * L) ≤ (1 - ‖z₀.val‖) / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨fun w hw => ?_, fun z hz => ?_⟩
  · rw [mem_ball, dist_eq_norm] at hw
    have : ‖w‖ ≤ ‖z₀.val‖ + ‖w - z₀.val‖ := by
      have := norm_add_le z₀.val (w - z₀.val); rwa [add_sub_cancel] at this
    simp only [D, mem_ball, dist_zero_right]
    linarith
  · rw [mem_ball, dist_eq_norm] at hz
    have h := hlip z z₀
    rw [abs_le] at h
    have : L * ‖z.val - z₀.val‖ ≤ ρ z₀ / 2 := by
      have := mul_le_mul_of_nonneg_left hz.le hL.le
      have e : L * (ρ z₀ / (2 * L)) = ρ z₀ / 2 := by field_simp
      linarith
    linarith

/-- The complexified weight is `2ε/ρ(z₀)`-Lipschitz on the ball of radius `ρ(z₀)/(2L)`. -/
theorem distWeight_lipschitzOnWith (hpos : ∀ z, 0 < ρ z)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 < L) (hb : BoundaryZero ρ)
    {a : D} {ε N : ℝ} (hε : 0 ≤ ε) (z₀ : D) :
    LipschitzOnWith (Real.toNNReal (2 * ε / ρ z₀)) (fun z => (distWeight ρ a ε N z : ℂ))
      (ball z₀.val (ρ z₀ / (2 * L))) := by
  obtain ⟨hsub, hnear⟩ := ball_scale_near hpos hlip hL hb z₀
  have hρ0 := hpos z₀
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  set x' : D := ⟨x, hsub hx⟩
  set y' : D := ⟨y, hsub hy⟩
  have hx' := hnear x' hx
  have hy' := hnear y' hy
  rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    show x = x'.val from rfl, show y = y'.val from rfl, distWeight_of_mem, distWeight_of_mem,
    ← mul_sub, abs_mul, abs_of_nonneg hε, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have h1 : |min (chainDist ρ x' a) N - min (chainDist ρ y' a) N| ≤
      |chainDist ρ x' a - chainDist ρ y' a| := abs_min_sub_min_le_max _ _ _ _ |>.trans
        (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])
  have h2 := abs_chainDist_sub_le hpos x' y' a
  have h3 : step ρ x' y' ≤ 2 / ρ z₀ * ‖x'.val - y'.val‖ := by
    rw [step, dist_D, div_le_iff₀ (lt_min (hpos x') (hpos y'))]
    have hmin : ρ z₀ / 2 ≤ min (ρ x') (ρ y') := le_min hx' hy'
    have : 2 / ρ z₀ * (ρ z₀ / 2) = 1 := by field_simp
    have hn := norm_nonneg (x'.val - y'.val)
    calc ‖x'.val - y'.val‖ = 2 / ρ z₀ * (ρ z₀ / 2) * ‖x'.val - y'.val‖ := by rw [this, one_mul]
      _ ≤ 2 / ρ z₀ * ‖x'.val - y'.val‖ * min (ρ x') (ρ y') := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_left hmin (by positivity)
  calc ε * |min (chainDist ρ x' a) N - min (chainDist ρ y' a) N|
      ≤ ε * (2 / ρ z₀ * ‖x'.val - y'.val‖) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) hε
    _ = 2 * ε / ρ z₀ * ‖x'.val - y'.val‖ := by ring

/-- PAPER: Main Axler Zheng.tex:87-96 (`ψ` is real, bounded and locally Lipschitz)
-/
theorem distWeight_locallyLipschitzOn (hpos : ∀ z, 0 < ρ z)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 < L) (hb : BoundaryZero ρ)
    {a : D} {ε N : ℝ} (hε : 0 ≤ ε) : LocallyLipschitzOn D (distWeight ρ a ε N) := by
  intro z hz
  set z₀ : D := ⟨z, hz⟩
  refine ⟨Real.toNNReal (2 * ε / ρ z₀), ball z (ρ z₀ / (2 * L)),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by have := hpos z₀; positivity)), ?_⟩
  have h := distWeight_lipschitzOnWith hpos hlip hL hb (a := a) (N := N) hε z₀
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have := h.dist_le_mul x hx y hy
  rwa [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← Real.dist_eq] at this

/-- PAPER: Main Axler Zheng.tex:87-96 (gradient at most `1/ρ` almost everywhere)
The weight satisfies `|ψ_z| ≤ 2ε/ρ` at every point of the disk. (Where `ψ` is not
differentiable, `fderiv` and hence `ψ_z` vanish.) -/
theorem norm_dz_distWeight_le (hpos : ∀ z, 0 < ρ z)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 < L) (hb : BoundaryZero ρ)
    {a : D} {ε N : ℝ} (hε : 0 ≤ ε) (z : D) :
    ‖dz (fun w => (distWeight ρ a ε N w : ℂ)) z.val‖ ≤ 2 * ε / ρ z := by
  have h := distWeight_lipschitzOnWith hpos hlip hL hb (a := a) (N := N) hε z
  have hn := norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds _ (by have := hpos z; positivity)) h
  rw [Real.coe_toNNReal _ (by have := hpos z; positivity)] at hn
  exact (norm_dz_le _ _).trans hn

end AxlerZhengPaper.Analysis
