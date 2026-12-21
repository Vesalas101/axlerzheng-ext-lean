import AxlerZhengPaper.Analysis.ClosureCutoff
import AxlerZhengPaper.Analysis.LemmaAScale

/-! # Support and overlap on boundary annuli -/

open MeasureTheory
open scoped ENNReal

namespace AxlerZhengPaper.Analysis

variable {ρ : D → ℝ} {R d ε : ℝ}

/-- PAPER: Main Axler Zheng.tex:519-524. Put the exceptional compact set inside a disk. -/
theorem annulus_lipschitz (hl : L₀ ρ) (hε : 0 < ε) :
    ∃ t : ℝ, t < 1 ∧ ∀ z w : D, t < ‖z.val‖ → t < ‖w.val‖ →
      |ρ z - ρ w| ≤ ε * ‖z.val - w.val‖ := by
  obtain ⟨E, hc, he⟩ := hl.2.2 ε hε
  obtain ⟨t, _, ht, hE⟩ := exists_norm_le_of_isCompact hc
  exact ⟨t, ht, fun z w hz hw => he z w (fun h => hz.not_ge (hE z h))
    (fun h => hw.not_ge (hE w h))⟩

/-- PAPER: Main Axler Zheng.tex:519-526. The support inclusion (cutoffsupport). -/
theorem cutoffSupport (hl : L₀ ρ) (hR : 0 < R) :
    ∃ t : ℝ, t < 1 ∧ ∀ z w : D, t < ‖z.val‖ → t < ‖w.val‖ →
      0 < overlap ρ R z w → nearScale ρ (3 * R) z w := by
  obtain ⟨t, ht, hlip⟩ := annulus_lipschitz hl (show 0 < 1 / (3 * R) by positivity)
  refine ⟨t, ht, fun z w hz hw hm => ?_⟩
  have hn : (Metric.ball z.val (R * ρ z) ∩ Metric.ball w.val (R * ρ w)).Nonempty := by
    by_contra h
    rw [overlap_eq, Set.not_nonempty_iff_eq_empty.mp h] at hm
    simp at hm
  obtain ⟨x, hx, hy⟩ := hn
  have hu : ‖z.val - w.val‖ < R * ρ z + R * ρ w := by
    rw [← dist_eq_norm]
    exact (dist_triangle _ x _).trans_lt (add_lt_add
      (by rw [dist_comm]; exact Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy))
  have h := hlip z w hz hw
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
  have ha := mul_le_mul_of_nonneg_right (le_abs_self (ρ z - ρ w)) (by positivity : 0 ≤ 3 * R)
  have hb := mul_le_mul_of_nonneg_right (neg_le_abs (ρ z - ρ w)) (by positivity : 0 ≤ 3 * R)
  unfold nearScale
  rcases le_total (ρ z) (ρ w) with hzw | hwz
  · rw [min_eq_left hzw]; linarith
  · rw [min_eq_right hwz]; linarith

/-- PAPER: Main Axler Zheng.tex:527-534. Quantitative disk inclusion and overlap.
The smaller comparison disk can be centered at either point. -/
theorem cutoffOverlapLower (hl : L₀ ρ) (hp : ∀ z, 0 < ρ z)
    (hd : 0 < d) (hdR : d < R) (hε : 0 < ε) :
    ∃ t : ℝ, t < 1 ∧ ∀ z w : D, t < ‖z.val‖ → t < ‖w.val‖ → nearScale ρ d z w →
      (1 - d / R) ^ 2 / (1 + ε * d) ≤ overlap ρ R z w := by
  obtain ⟨t, ht, hlip⟩ := annulus_lipschitz hl hε
  refine ⟨t, ht, fun z w hz hw hnear => ?_⟩
  let b := min (ρ z) (ρ w)
  have hb : 0 < b := lt_min (hp z) (hp w)
  have hR := hd.trans hdR
  have hs : 0 < (R - d) * b := mul_pos (sub_pos.mpr hdR) hb
  have hdist : dist z.val w.val ≤ d * b := by rw [dist_eq_norm]; exact hnear
  have hsub : Metric.ball z.val ((R - d) * b) ⊆
      Metric.ball z.val (R * ρ z) ∩ Metric.ball w.val (R * ρ w) := by
    intro x hx
    have hx' := Metric.mem_ball.mp hx
    refine ⟨Metric.mem_ball.mpr ?_, Metric.mem_ball.mpr ?_⟩
    · exact hx'.trans_le ((mul_le_mul_of_nonneg_right (sub_le_self R hd.le) hb.le).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le))
    · refine (dist_triangle _ z.val _).trans_lt ((add_lt_add_of_lt_of_le hx' hdist).trans_le ?_)
      rw [sub_mul, sub_add_cancel]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le
  have harea : ((R - d) * b) ^ 2 ≤
      planeArea.real (Metric.ball z.val (R * ρ z) ∩ Metric.ball w.val (R * ρ w)) := by
    have hf : planeArea (Metric.ball z.val (R * ρ z) ∩ Metric.ball w.val (R * ρ w)) < ⊤ :=
      (measure_mono Set.inter_subset_left).trans_lt
        ((planeArea_ball z.val (mul_pos hR (hp z)).le).trans_lt ENNReal.ofReal_lt_top)
    have h := ENNReal.toReal_mono hf.ne (measure_mono hsub)
    rw [planeArea_ball _ hs.le, ENNReal.toReal_ofReal (sq_nonneg _)] at h
    exact h
  have hpw : ρ z * ρ w ≤ b ^ 2 * (1 + ε * d) := by
    have h := (hlip z w hz hw).trans (mul_le_mul_of_nonneg_left hnear hε.le)
    have h1 := (le_abs_self _).trans h
    have h2 := (neg_le_abs _).trans h
    unfold b
    rcases le_total (ρ z) (ρ w) with hzw | hwz
    · rw [min_eq_left hzw] at h2 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h2 (hp z).le]
    · rw [min_eq_right hwz] at h1 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h1 (hp w).le]
  rw [overlap_eq]
  have hz' := hp z
  have hw' := hp w
  calc
    _ = ((R - d) * b) ^ 2 / (R ^ 2 * (b ^ 2 * (1 + ε * d))) := by field_simp
    _ ≤ _ := by
      rw [show R * ρ z * (R * ρ w) = R ^ 2 * (ρ z * ρ w) by ring]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hpw (sq_nonneg R))).trans
          (div_le_div_of_nonneg_right harea (by positivity))

/-- PAPER: Main Axler Zheng.tex:527-534. Uniform epsilon form of (overlap). -/
theorem cutoffOverlap (hl : L₀ ρ) (hp : ∀ z, 0 < ρ z)
    (hd : 0 < d) (hdR : d < R) (hε : 0 < ε) :
    ∃ t : ℝ, t < 1 ∧ ∀ z w : D, t < ‖z.val‖ → t < ‖w.val‖ → nearScale ρ d z w →
      1 - overlap ρ R z w ≤ 2 * d / R + ε := by
  obtain ⟨t, ht, h⟩ := cutoffOverlapLower hl hp hd hdR (div_pos hε hd)
  refine ⟨t, ht, fun z w hz hw hn => ?_⟩
  have he := h z w hz hw hn
  rw [div_mul_cancel₀ _ hd.ne', div_le_iff₀ (by positivity)] at he
  have hm := (overlap_bounds hp (hd.trans hdR) z w).2
  rw [mul_div_assoc]
  nlinarith [sq_nonneg (d / R), mul_le_mul_of_nonneg_right hm hε.le]

#print axioms annulus_lipschitz
#print axioms cutoffSupport
#print axioms cutoffOverlapLower
#print axioms cutoffOverlap

end AxlerZhengPaper.Analysis
