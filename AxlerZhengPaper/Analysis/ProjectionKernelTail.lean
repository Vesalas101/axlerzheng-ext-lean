import AxlerZhengPaper.Analysis.KernelEstimates
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Projection tails from fourth-order decay

This part of Lemma B precedes the uniform integral bound (8).
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Classical

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:240-251
The plane integral of the inverse cube outside a disk, in ordinary area. -/
theorem planeInverseCube {s : ℝ} (hs : 0 < s) :
    (∫⁻ x : ℂ, ENNReal.ofReal ((Ioi s).indicator (fun r : ℝ => 1 / r ^ 3) ‖x‖)) =
      ENNReal.ofReal (2 * Real.pi / s) := by
  let f := (Ioi s).indicator (fun r : ℝ => 1 / r ^ 3)
  have hf : (fun r : ℝ => r ^ (Module.finrank ℝ ℂ - 1) • f r) =
      (Ioi s).indicator (fun r : ℝ => r ^ (-2 : ℝ)) := by
    funext r
    by_cases hr : r ∈ Ioi s
    · have h := hs.trans hr
      simp only [f, indicator_of_mem hr, Complex.finrank_real_complex, Nat.reduceSub,
        pow_one, smul_eq_mul, Real.rpow_neg h.le, Real.rpow_ofNat]
      field_simp
    · simp [f, hr]
  have hi : Integrable (fun x : ℂ => f ‖x‖) := by
    rw [integrable_fun_norm_addHaar volume (f := f), hf]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs)).integrableOn
  have hn : 0 ≤ᵐ[volume] (fun x : ℂ => f ‖x‖) := by
    filter_upwards with x
    by_cases h : ‖x‖ ∈ Ioi s
    · simp only [Pi.zero_apply, f, indicator_of_mem h]
      positivity
    · simp [f, h]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_fun_norm_addHaar volume f, hf,
    setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right (Ioi_subset_Ioi hs.le),
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs]
  have hv : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [hv, Complex.finrank_real_complex, nsmul_eq_mul, smul_eq_mul]
  congr 1
  norm_num
  rw [Real.rpow_neg hs.le, Real.rpow_one]
  ring

/-- PAPER: Main Axler Zheng.tex:240-251
Translation and restriction to normalized disk area give the factor 2. -/
theorem diskInverseCubeBound (z : D) {s A : ℝ} (hs : 0 < s) (hA : 0 ≤ A)
    (f : D → ℂ) (hf : ∀ w, f w ≠ 0 →
      s < ‖z.val - w.val‖ ∧ ‖f w‖ ≤ A / ‖z.val - w.val‖ ^ 3) :
    (∫⁻ w, ‖f w‖ₑ ∂(dA.comap (Subtype.val : D → ℂ))) ≤ ENNReal.ofReal (2 * A / s) := by
  let g (x : ℂ) := ENNReal.ofReal ((Ioi s).indicator (fun r : ℝ => 1 / r ^ 3) ‖x‖)
  refine le_trans (lintegral_mono (g := fun w : D => ENNReal.ofReal A * g (w.val - z.val)) ?_) ?_
  · intro w
    by_cases hw : f w = 0
    · simp [hw]
    obtain ⟨hd, hb⟩ := hf w hw
    dsimp only [g]
    rw [norm_sub_rev, indicator_of_mem (mem_Ioi.mpr hd), ← ENNReal.ofReal_mul hA,
      ← ofReal_norm, mul_one_div]
    exact ENNReal.ofReal_le_ofReal hb
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_subtype_comap (show MeasurableSet D from measurableSet_ball)
        (fun w => g (w - z.val)), diskAreaRestrict, dA, lintegral_smul_measure]
    simp only [smul_eq_mul]
    have hle := lintegral_mono' (show volume.restrict D ≤ volume from Measure.restrict_le_self)
      (le_refl (fun w : ℂ => g (w - z.val)))
    rw [lintegral_sub_right_eq_self (μ := volume) g z.val, show (∫⁻ x, g x) = _ from planeInverseCube hs] at hle
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle zero_le) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi), ← ENNReal.ofReal_mul hA]
    apply le_of_eq
    congr 1
    field_simp

/-- PAPER: Main Axler Zheng.tex:232-254
The projection kernel has Schur tails bounded by a constant times 1/R.
The proof uses (7) only at M = 4 and does not require (8). -/
theorem projectionKernelTail {Q : ℂ → ℝ} {ρ : D → ℝ} (hρ : ScaleFor Q ρ)
    (hdecay : DecayEstimate Q ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      SchurBound (fun z w => if nearScale ρ R z w then 0 else
        weightedOpKernel Q (1 : H Q →L[ℂ] H Q) z w) (C / R) := by
  obtain ⟨L, hL, hlip⟩ := hρ.2.1.1
  obtain ⟨C, hC, hB⟩ := hdecay 4 (by norm_num)
  let δ := 1 / (1 + L)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨2 * C / δ, by positivity, fun R hR => ?_⟩
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let F (z w : D) := if nearScale ρ R z w then 0 else
    weightedOpKernel Q (1 : H Q →L[ℂ] H Q) z w
  have row (z : D) : (∫⁻ w, ‖F z w‖ₑ ∂(dA.comap (Subtype.val : D → ℂ))) ≤
      ENNReal.ofReal (2 * C / δ / R) := by
    have hz := hρ.1 z
    rw [show 2 * C / δ / R = 2 * (C / R * ρ z) / (δ * ρ z) by field_simp]
    apply diskInverseCubeBound z (mul_pos hδ hz) (by positivity)
    intro w hw
    have hn : ¬nearScale ρ R z w := fun h => hw (ite_eq_left h)
    have hw' := hρ.1 w
    let t := min (ρ z) (ρ w)
    let d := ‖z.val - w.val‖
    have ht : 0 < t := lt_min hz hw'
    have htd : R * t < d := lt_of_not_ge hn
    have hd := (mul_pos hR' ht).trans htd
    have hne : z ≠ w := by
      rintro rfl
      simp [d] at hd
    constructor
    · have hsmall : t < d := (le_mul_of_one_le_left ht.le hR).trans_lt htd
      have hcomp : ρ z ≤ t + L * d := by
        have hh : ρ z - ρ w ≤ L * d := (le_abs_self _).trans (hlip z w)
        unfold t
        rcases le_total (ρ z) (ρ w) with h | h
        · rw [min_eq_left h]
          exact le_add_of_nonneg_right (by positivity)
        · rw [min_eq_right h]
          linarith
      change 1 / (1 + L) * ρ z < d
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
      linarith
    · dsimp only [F]
      rw [ite_eq_right hn]
      refine (hB z w hne).trans ?_
      rw [Real.rpow_ofNat]
      change C / (ρ z * ρ w) * (t / d) ^ 4 ≤ C / R * ρ z / d ^ 3
      have ht3 : t ^ 3 ≤ ρ z ^ 2 * ρ w := by
        rw [pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ ht.le (min_le_left _ _) 2)
          (min_le_right _ _) ht.le (sq_nonneg _)
      calc
        _ = C / (ρ z * ρ w) * (t / d) * (t ^ 3 / d ^ 3) := by ring
        _ ≤ C / (ρ z * ρ w) * (1 / R) * (ρ z ^ 2 * ρ w / d ^ 3) := by
          have ht1 : t / d ≤ 1 / R := (div_le_div_iff₀ hd hR').mpr (by linarith)
          gcongr
        _ = _ := by field_simp
  refine ⟨row, fun w => ?_⟩
  refine le_trans (lintegral_mono (g := fun z => ‖F w z‖ₑ) ?_) (row w)
  intro z
  have hsym : nearScale ρ R z w ↔ nearScale ρ R w z := by
    unfold nearScale
    rw [norm_sub_rev, min_comm]
  change ‖F z w‖ₑ ≤ _
  simp only [F, hsym, ← ofReal_norm]
  split
  · exact le_rfl
  · simp only [weightedOpKernel, one_apply_eq_self, norm_smul,
      mul_comm (Real.exp (-Q z.val)), norm_inner_symm (𝕜 := ℂ) (K Q z), le_refl]

end AxlerZhengPaper.Analysis
