import AxlerZhengPaper.Analysis.TheoremProof
import AxlerZhengPaper.Analysis.WeightedDiskEmbedding
import AxlerZhengPaper.Analysis.LocalMeanValueEstimate

/-!
# Pointwise upper bound for weighted Bergman functions

For `Q ∈ W₀` with an admissible scale `ρ`, every holomorphic representative `g` of
`f ∈ H Q` satisfies `|g(z)| e^{-Q(z)} ≤ C ‖f‖ / ρ(z)`. This is the upper half of the
diagonal estimate (6), proved by a local sub-mean-value argument: on the disk of radius
`ρ(z) / (2L)` the Laplacian of `Q` is at most a
fixed multiple of `ρ(z)⁻²`, so `|g|² e^{-2Q + A|w-z|²/2}` is subharmonic there.
-/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:59-66
A Lipschitz scale tending to zero at the boundary is at most `L` times the distance to
the boundary. -/
theorem scale_le_lip_mul_dist {ρ : D → ℝ} {L : ℝ}
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hb : BoundaryZero ρ) (z : D) :
    ρ z ≤ L * (1 - ‖z.val‖) := by
  have hz1 : ‖z.val‖ < 1 := by simpa [D, mem_ball, dist_zero_right] using z.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, _, ht1, hbt⟩ := hb ε hε
  set m := max t ‖z.val‖ with hm
  have hm1 : m < 1 := max_lt ht1 hz1
  set s := (m + 1) / 2 with hs
  have hms : m < s := by linarith
  have hs1 : s < 1 := by linarith
  have hs0 : 0 ≤ s := by linarith [le_max_right t ‖z.val‖, norm_nonneg z.val]
  have hzs : ‖z.val‖ ≤ s := (le_max_right _ _).trans hms.le
  set u : ℂ := if z.val = 0 then 1 else z.val / ‖z.val‖ with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def]
    split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr h)]
  have hzu : z.val = (‖z.val‖ : ℂ) * u := by
    rw [hu_def]
    split_ifs with h
    · simp [h]
    · have : (‖z.val‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      field_simp
  have hnw : ‖(s : ℂ) * u‖ = s := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hw : (s : ℂ) * u ∈ D := by
    show _ ∈ ball (0 : ℂ) 1
    rw [mem_ball, dist_zero_right, hnw]; exact hs1
  set w : D := ⟨(s : ℂ) * u, hw⟩
  have hd : ‖z.val - w.val‖ = s - ‖z.val‖ := by
    change ‖z.val - (s : ℂ) * u‖ = _
    conv_lhs => rw [hzu]
    rw [← sub_mul, norm_mul, hu, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
  have hρw : ρ w < ε := by
    have h := hbt w (by change t < ‖(s : ℂ) * u‖; rw [hnw]; exact (le_max_left _ _).trans_lt hms)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans_lt h
  have hl := (le_abs_self _).trans (hlip z w)
  rw [hd] at hl
  have hpos : 0 < s - ‖z.val‖ := by linarith [le_max_right t ‖z.val‖]
  have hL : 0 ≤ L := by
    have h := (abs_nonneg _).trans (hlip z w)
    rw [hd] at h
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h) hpos
  have hmono := mul_le_mul_of_nonneg_left (show s - ‖z.val‖ ≤ 1 - ‖z.val‖ by linarith) hL
  linarith

/-- INTERNAL: The weighted norm of `f ∈ H Q` as an integral of a holomorphic
representative against Lebesgue measure on the disk.
TEXLINE: Main Axler Zheng.tex:27-32 -/
theorem lintegral_disk_eq_norm_sq {Q : ℂ → ℝ} (hQ : W₀ Q) (f : H Q) {g : ℂ → ℂ}
    (he : ⇑f.val =ᵐ[WeightedArea Q] g) :
    ∫⁻ w in D, ENNReal.ofReal (‖g w‖ ^ 2 * Real.exp (-2 * Q w)) =
      ENNReal.ofReal (Real.pi * ‖f‖ ^ 2) := by
  have hf := Lp.aestronglyMeasurable f.val
  have hpow : eLpNorm f.val 2 (WeightedArea Q) ^ (2 : ℝ) =
      ∫⁻ w, ‖f.val w‖ₑ ^ (2 : ℝ) ∂WeightedArea Q := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
    simpa using h
  have hfin : eLpNorm f.val 2 (WeightedArea Q) ≠ ∞ := (Lp.memLp f.val).eLpNorm_ne_top
  have hg2 : AEMeasurable (fun w => ‖g w‖ₑ ^ (2 : ℝ)) (WeightedArea Q) :=
    (hf.aemeasurable.enorm.pow_const (2 : ℝ)).congr (he.mono fun w hw => by simp only [hw])
  have hchange := lintegral_withDensity_eq_lintegral_mul₀' (diskWeightMeasurable hQ) hg2
  have hI : ∫⁻ w, ‖f.val w‖ₑ ^ (2 : ℝ) ∂WeightedArea Q =
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ w in D, ENNReal.ofReal (‖g w‖ ^ 2 * Real.exp (-2 * Q w)) := by
    have hcongr : (fun w => ‖f.val w‖ₑ ^ (2 : ℝ)) =ᵐ[WeightedArea Q]
        fun w => ‖g w‖ₑ ^ (2 : ℝ) := he.mono fun w hw => by simp only [hw]
    rw [lintegral_congr_ae hcongr]
    rw [WeightedArea, hchange, dA, lintegral_smul_measure, smul_eq_mul]
    congr 1
    refine lintegral_congr fun w => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (by positivity), mul_comm, ← ofReal_norm, ENNReal.ofReal_pow
      (norm_nonneg _), ← ENNReal.rpow_natCast]
    norm_num
  have hnorm : ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ w, ‖f.val w‖ₑ ^ (2 : ℝ) ∂WeightedArea Q := by
    rw [← hpow]
    change ENNReal.ofReal (‖f.val‖ ^ 2) = _
    rw [Lp.norm_def, ← ENNReal.toReal_pow, ENNReal.ofReal_toReal (ENNReal.pow_ne_top hfin)]
    norm_num
  rw [hI] at hnorm
  have hπ : ENNReal.ofReal Real.pi * ENNReal.ofReal (1 / Real.pi) = 1 := by
    rw [← ENNReal.ofReal_mul Real.pi_pos.le, mul_one_div_cancel Real.pi_pos.ne',
      ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul Real.pi_pos.le, hnorm, ← mul_assoc, hπ, one_mul]

/-- PAPER: Main Axler Zheng.tex:81-86 (upper half of eq:diag)
The pointwise evaluation bound `|g(z)| ≤ C e^{Q(z)} ρ(z)⁻¹ ‖f‖` for every scale of `Q`. -/
theorem bergmanPointwiseBound {Q : ℂ → ℝ} (hQ : W₀ Q) (ρ : D → ℝ) (hρ : ScaleFor Q ρ) :
    ∃ C : ℝ, 0 < C ∧ bergmanEvalControl Q (fun z => C / ρ z / Real.exp (-Q z.val)) := by
  obtain ⟨hpos, ⟨⟨L, hL, hlip⟩, hb, -⟩, c0, C0, hc0, -, hsc⟩ := hρ
  set K : ℝ := 1 / (c0 ^ 2 * L ^ 2) with hK
  refine ⟨2 * L * Real.exp (K / 4), by positivity, ?_⟩
  intro f g hg he z
  show ‖g z.val‖ ≤ 2 * L * Real.exp (K / 4) / ρ z / Real.exp (-Q z.val) * ‖f‖
  have hz1 : ‖z.val‖ < 1 := by simpa [D, mem_ball, dist_zero_right] using z.2
  have hρz0 := hpos z
  set r : ℝ := ρ z / (2 * L) with hr_def
  have hr : 0 < r := by positivity
  have hρz := scale_le_lip_mul_dist hlip hb z
  have hrle : r ≤ (1 - ‖z.val‖) / 2 := by
    rw [hr_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hball : closedBall z.val r ⊆ D := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    show w ∈ ball (0 : ℂ) 1
    rw [mem_ball, dist_zero_right]
    have := norm_le_norm_add_norm_sub' w z.val
    linarith
  set A : ℝ := 4 / (c0 ^ 2 * ρ z ^ 2) with hA_def
  have hA : ∀ x ∈ closedBall z.val r, Laplacian.laplacian Q x ≤ A := by
    intro x hx
    set xw : D := ⟨x, hball hx⟩
    have hdist : ‖z.val - xw.val‖ ≤ r := by
      rw [mem_closedBall, dist_eq_norm] at hx
      change ‖z.val - x‖ ≤ r
      rwa [norm_sub_rev]
    have hρx : ρ z / 2 ≤ ρ xw := by
      have h1 := (le_abs_self _).trans (hlip z xw)
      have h2 : L * ‖z.val - xw.val‖ ≤ L * r := mul_le_mul_of_nonneg_left hdist hL.le
      have h3 : L * r = ρ z / 2 := by rw [hr_def]; field_simp
      linarith
    have hxpos := hpos xw
    have hΔpos : 0 < Laplacian.laplacian Q x := hQ.2.1 x (hball hx)
    have h1 := (hsc xw).1
    have hsq : Real.sqrt (Laplacian.laplacian Q x) ≤ 1 / (c0 * ρ xw) := by
      have hs := Real.sqrt_pos.mpr hΔpos
      rw [le_div_iff₀ hs] at h1
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_comm (c0 * ρ xw) (Real.sqrt (Laplacian.laplacian Q x))]
    have hle : Laplacian.laplacian Q x ≤ (1 / (c0 * ρ xw)) ^ 2 := by
      rw [← Real.sq_sqrt hΔpos.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    refine hle.trans ?_
    have hsq2 : ρ z ^ 2 ≤ 4 * ρ xw ^ 2 := by nlinarith
    rw [hA_def, div_pow, one_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsq2 (sq_nonneg c0)]
  have hloc := local_weighted_mean_bound (show IsOpen D from isOpen_ball) hg hQ.1 hr hball
    (by positivity) hA
  have hAr : A * r ^ 2 / 2 = K / 2 := by
    rw [hA_def, hr_def, hK]; field_simp; ring
  rw [hAr] at hloc
  have hball' : ball z.val r ⊆ D := ball_subset_closedBall.trans hball
  have hint : ∫⁻ w in ball z.val r, ENNReal.ofReal (‖g w‖ ^ 2 * Real.exp (-2 * Q w)) ≤
      ENNReal.ofReal (Real.pi * ‖f‖ ^ 2) :=
    (lintegral_mono_set hball').trans (lintegral_disk_eq_norm_sq hQ f he).le
  have hmain : ENNReal.ofReal (Real.pi * r ^ 2 * (‖g z.val‖ ^ 2 * Real.exp (-2 * Q z.val))) ≤
      ENNReal.ofReal (Real.exp (K / 2)) * ENNReal.ofReal (Real.pi * ‖f‖ ^ 2) :=
    hloc.trans (by gcongr)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  set e := Real.exp (-Q z.val) with he_def
  set k := Real.exp (K / 4) with hk_def
  have hE : Real.exp (-2 * Q z.val) = e ^ 2 := by
    rw [he_def, ← Real.exp_nat_mul]; ring_nf
  have hE2 : Real.exp (K / 2) = k ^ 2 := by
    rw [hk_def, ← Real.exp_nat_mul]; ring_nf
  rw [hE, hE2] at hmain
  have he0 : 0 < e := Real.exp_pos _
  have hRHS : 0 ≤ 2 * L * k / ρ z / e * ‖f‖ := by positivity
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hRHS two_ne_zero]
  have h' : Real.pi * (‖g z.val‖ ^ 2 * (r ^ 2 * e ^ 2)) ≤ Real.pi * (k * ‖f‖) ^ 2 := by
    calc Real.pi * (‖g z.val‖ ^ 2 * (r ^ 2 * e ^ 2))
        = Real.pi * r ^ 2 * (‖g z.val‖ ^ 2 * e ^ 2) := by ring
      _ ≤ k ^ 2 * (Real.pi * ‖f‖ ^ 2) := hmain
      _ = _ := by ring
  have key : ‖g z.val‖ ^ 2 ≤ (k * ‖f‖) ^ 2 / (r ^ 2 * e ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left h' Real.pi_pos
  refine key.trans (le_of_eq ?_)
  rw [hr_def]
  field_simp

end AxlerZhengPaper.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r9 · proved · sub-mean-value route (`SubMeanValue`, `AreaSubMeanValue`,
  `LocalMeanValueEstimate`), no harmonic conjugate needed for the upper bound
-/
