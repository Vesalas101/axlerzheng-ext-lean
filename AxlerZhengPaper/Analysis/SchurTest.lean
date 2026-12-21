import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Schur's test on complex L² -/

open MeasureTheory
open scoped ENNReal NNReal

namespace AxlerZhengPaper.Analysis

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- INTERNAL: Express the unit sphere condition as an integral of squared norms.
TEXLINE: Main Axler Zheng.tex:103-110 -/
theorem schurUnitSquare (f : Lp ℂ 2 μ) (hf : ‖f‖ = 1) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = 1 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable f)
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two,
    ← Lp.enorm_def, ← ofReal_norm, hf, ENNReal.ofReal_one, one_pow] at h
  simpa only [ofReal_norm] using h.symm

/-- INTERNAL: The scalar inequality used to estimate the bilinear form in Schur's test.
TEXLINE: Main Axler Zheng.tex:103-110 -/
theorem schurUnitPair (a b c : ℂ) :
    2 * (‖a‖ₑ * ‖b‖ₑ * ‖c‖ₑ) ≤ ‖a‖ₑ * ‖b‖ₑ ^ 2 + ‖a‖ₑ * ‖c‖ₑ ^ 2 := by
  have h : 2 * (‖a‖ * ‖b‖ * ‖c‖) ≤ ‖a‖ * ‖b‖ ^ 2 + ‖a‖ * ‖c‖ ^ 2 := by
    nlinarith [mul_nonneg (norm_nonneg a) (sq_nonneg (‖b‖ - ‖c‖))]
  simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ ‖a‖ * ‖b‖ ^ 2) (by positivity : 0 ≤ ‖a‖ * ‖c‖ ^ 2),
    ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ ‖a‖ * ‖b‖), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h

variable [SFinite μ]

/-- INTERNAL: Tonelli and the two section bounds control the absolute bilinear form.
TEXLINE: Main Axler Zheng.tex:103-110 -/
theorem schurBilinear {F : X → X → ℂ} (hF : Measurable (Function.uncurry F))
    {c : ℝ≥0∞} (hr : ∀ x, (∫⁻ y, ‖F x y‖ₑ ∂μ) ≤ c)
    (hc : ∀ y, (∫⁻ x, ‖F x y‖ₑ ∂μ) ≤ c)
    (f g : Lp ℂ 2 μ) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    (∫⁻ x, ∫⁻ y, ‖F x y‖ₑ * ‖f y‖ₑ * ‖g x‖ₑ ∂μ ∂μ) ≤ c := by
  have hm : AEMeasurable (fun p : X × X => ‖F p.1 p.2‖ₑ) (μ.prod μ) :=
    hF.enorm.aemeasurable
  have hfm : AEMeasurable (fun p : X × X => ‖f p.2‖ₑ) (μ.prod μ) :=
    (Lp.aestronglyMeasurable f).aemeasurable.enorm.comp_snd
  have hgm : AEMeasurable (fun p : X × X => ‖g p.1‖ₑ) (μ.prod μ) :=
    (Lp.aestronglyMeasurable g).aemeasurable.enorm.comp_fst
  have h1 : AEMeasurable (fun p : X × X => ‖F p.1 p.2‖ₑ * ‖f p.2‖ₑ ^ 2) (μ.prod μ) := hm.mul (hfm.pow_const (2 : ℕ))
  have h2 : AEMeasurable (fun p : X × X => ‖F p.1 p.2‖ₑ * ‖g p.1‖ₑ ^ 2) (μ.prod μ) := hm.mul (hgm.pow_const (2 : ℕ))
  have aux (u : Lp ℂ 2 μ) (hu : ‖u‖ = 1) (G : X → X → ℂ)
      (hG : ∀ x, (∫⁻ y, ‖G x y‖ₑ ∂μ) ≤ c) :
      (∫⁻ x, ∫⁻ y, ‖G x y‖ₑ * ‖u x‖ₑ ^ 2 ∂μ ∂μ) ≤ c := by
    calc
      _ ≤ ∫⁻ x, c * ‖u x‖ₑ ^ 2 ∂μ := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [lintegral_mul_const' _ _ (by finiteness)]
        exact mul_le_mul_of_nonneg_right (hG x) zero_le
      _ = c := by
        rw [lintegral_const_mul'' _ ((Lp.aestronglyMeasurable u).aemeasurable.enorm.pow_const _),
          schurUnitSquare u hu, mul_one]
  have h3 : AEMeasurable (fun p : X × X => ‖F p.1 p.2‖ₑ * ‖f p.2‖ₑ * ‖g p.1‖ₑ) (μ.prod μ) :=
    (hm.mul hfm).mul hgm
  refine (lintegral_prod _ h3).symm.le.trans ?_
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, two_mul c]
  refine le_trans (lintegral_mono (fun p => schurUnitPair (F p.1 p.2) (f p.2) (g p.1))) ?_
  rw [lintegral_add_left' h1, lintegral_prod_symm _ h1, lintegral_prod _ h2]
  exact add_le_add (aux f hf (fun y x => F x y) hc) (aux g hg F hr)

/-- PAPER: Main Axler Zheng.tex:103-110
Schur's test for an operator on complex L² given by a measurable kernel. -/
theorem schurTestL2 {F : X → X → ℂ} (hF : Measurable (Function.uncurry F))
    {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ x, (∫⁻ y, ‖F x y‖ₑ ∂μ) ≤ ENNReal.ofReal c)
    (hcol : ∀ y, (∫⁻ x, ‖F x y‖ₑ ∂μ) ≤ ENNReal.ofReal c)
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ f, ∀ᵐ x ∂μ, T f x = ∫ y, F x y * f y ∂μ) :
    ‖T‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hc
  intro f g hf hg
  refine (RCLike.re_le_norm _).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff hc).mp
  rw [ofReal_norm, L2.inner_def]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  refine le_trans ?_ (schurBilinear hF hr hcol f g hf hg)
  apply lintegral_mono_ae
  filter_upwards [hT f] with x hx
  rw [hx, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)).trans ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm,
    lintegral_mul_const' _ _ (by finiteness)]
  apply mul_le_mul_of_nonneg_right _ zero_le
  simpa only [enorm_mul] using enorm_integral_le_lintegral_enorm (μ := μ) (fun y => F x y * f y)

end AxlerZhengPaper.Analysis
