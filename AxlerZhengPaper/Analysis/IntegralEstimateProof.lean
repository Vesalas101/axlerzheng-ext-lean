import AxlerZhengPaper.Analysis.ProjectionKernelTail
import AxlerZhengPaper.Analysis.BergmanPointwiseBound

/-! # The integral estimate (8) from the decay estimate (7)

Split the row of the projection kernel
at radius one. Near the diagonal the upper half of (6) bounds the kernel by
`C² / (ρ z ρ w)` on a disk of radius comparable to `ρ z`; off the diagonal the
projection tail `projectionKernelTail`, which uses (7) at M = 4 only, applies.
The upper half of (6) is already a consequence of the pointwise evaluation
bound, so no part of (6) is assumed here.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:83-86
The upper inequality in (6), from the pointwise evaluation bound. -/
theorem diagonalUpperEstimate {Q : ℂ → ℝ} (hQ : W₀ Q) {ρ : D → ℝ} (hρ : ScaleFor Q ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : D, Real.exp (-Q z.val) * ‖K Q z‖ ≤ C / ρ z := by
  obtain ⟨C, hC, hb⟩ := bergmanPointwiseBound hQ ρ hρ
  have hc : Continuous (fun z : D => C / ρ z / Real.exp (-Q z.val)) :=
    (continuous_const.div (scaleContinuous hρ.2.1) (fun z => (hρ.1 z).ne')).div
      (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg)
      (fun z => (Real.exp_pos _).ne')
  refine ⟨C, hC, fun z => ?_⟩
  have hz := hρ.1 z
  have he := Real.exp_pos (-Q z.val)
  have h := bergmanKernelNormBound hb hc z (by positivity)
  calc Real.exp (-Q z.val) * ‖K Q z‖
      ≤ Real.exp (-Q z.val) * (C / ρ z / Real.exp (-Q z.val)) :=
        mul_le_mul_of_nonneg_left h he.le
    _ = C / ρ z := by field_simp

/-- PAPER: Main Axler Zheng.tex:83-86,97-100
Cauchy–Schwarz and the upper half of (6) bound the projection kernel. -/
theorem projectionKernelBound {Q : ℂ → ℝ} {ρ : D → ℝ} {C : ℝ}
    (hdiag : ∀ z : D, Real.exp (-Q z.val) * ‖K Q z‖ ≤ C / ρ z) (z w : D) :
    ‖weightedOpKernel Q (1 : H Q →L[ℂ] H Q) z w‖ ≤ C ^ 2 / (ρ z * ρ w) := by
  have hk (a : D) : ‖k Q a‖ ≤ 1 := by
    rw [k, norm_smul, norm_inv, norm_norm]
    by_cases h : ‖K Q a‖ = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have h := weightedOpKernelBound hdiag (1 : H Q →L[ℂ] H Q) z w (δ := 1) (by
    calc ‖inner ℂ (k Q z) ((1 : H Q →L[ℂ] H Q) (k Q w))‖ ≤ ‖k Q z‖ * ‖k Q w‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (hk z) (hk w) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1)
  simpa using h

/-- PAPER: Main Axler Zheng.tex:97-100,232-254
The uniform integral estimate (8), derived from (7) at M = 4. Rows split at radius
one: `nearRowEstimate` bounds the near part using
the upper half of (6), and `projectionKernelTail` bounds the far part. -/
theorem integralEstimateOfDecay {Q : ℂ → ℝ} (hQ : W₀ Q) {ρ : D → ℝ} (hρ : ScaleFor Q ρ)
    (hdecay : DecayEstimate Q ρ) : IntegralEstimate Q := by
  obtain ⟨C, -, hup⟩ := diagonalUpperEstimate hQ hρ
  obtain ⟨T, hT, htail⟩ := projectionKernelTail hρ hdecay
  obtain ⟨L, hL, hlip⟩ := hρ.2.1.1
  obtain ⟨Cb, -, hb⟩ := bergmanPointwiseBound hQ ρ hρ
  have hc : Continuous (fun z : D => Cb / ρ z / Real.exp (-Q z.val)) :=
    (continuous_const.div (scaleContinuous hρ.2.1) (fun z => (hρ.1 z).ne')).div
      (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg)
      (fun z => (Real.exp_pos _).ne')
  let _ : CompleteSpace (H Q) := bergmanCompleteOfLocalBound hb hc
  have hm := weightedKernelMeasurable hQ (bergmanKernelSpec hb hc) (1 : H Q →L[ℂ] H Q)
  have hρc := scaleContinuous hρ.2.1
  let B := weightedOpKernel Q (1 : H Q →L[ℂ] H Q)
  have ha : 0 ≤ C ^ 2 * (1 + L * 1) * 1 ^ 2 := by positivity
  have hT1 : 0 ≤ T / 1 := by positivity
  refine ⟨C ^ 2 * (1 + L * 1) * 1 ^ 2 + T / 1, by positivity, fun z => ?_⟩
  let f : D → ℂ := fun w => if nearScale ρ 1 z w then B z w else 0
  let g : D → ℂ := fun w => if nearScale ρ 1 z w then 0 else B z w
  have hmB : Measurable (fun w => B z w) := hm.comp (measurable_const.prodMk measurable_id)
  have hs : MeasurableSet {w : D | nearScale ρ 1 z w} := by
    have := hρc.measurable
    exact measurableSet_le (f := fun w : D => ‖z.val - w.val‖)
      (g := fun w : D => 1 * min (ρ z) (ρ w)) (by fun_prop) (by fun_prop)
  have hmf : Measurable f := Measurable.ite hs hmB measurable_const
  have hnear := nearRowEstimate hρ.1 hL one_pos (sq_nonneg C) hlip z f (by
    intro w hw
    by_cases h : nearScale ρ 1 z w
    · refine ⟨h, ?_⟩
      simp only [f, h, ite_true]
      exact projectionKernelBound hup z w
    · simp [f, h] at hw)
  have hfar := (htail 1 le_rfl).1 z
  calc (∫⁻ w, ‖B z w‖ₑ ∂(dA.comap (Subtype.val : D → ℂ)))
      = ∫⁻ w, ‖f w‖ₑ + ‖g w‖ₑ ∂(dA.comap (Subtype.val : D → ℂ)) := by
        refine lintegral_congr fun w => ?_
        by_cases h : nearScale ρ 1 z w <;> simp [f, g, B, h]
    _ = (∫⁻ w, ‖f w‖ₑ ∂(dA.comap (Subtype.val : D → ℂ))) +
          ∫⁻ w, ‖g w‖ₑ ∂(dA.comap (Subtype.val : D → ℂ)) :=
        lintegral_add_left hmf.enorm _
    _ ≤ ENNReal.ofReal (C ^ 2 * (1 + L * 1) * 1 ^ 2) + ENNReal.ofReal (T / 1) :=
        add_le_add hnear hfar
    _ = ENNReal.ofReal (C ^ 2 * (1 + L * 1) * 1 ^ 2 + T / 1) :=
        (ENNReal.ofReal_add ha hT1).symm

end AxlerZhengPaper.Analysis
