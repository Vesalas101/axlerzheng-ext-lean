import AxlerZhengPaper.Analysis.TheoremProof
import Mathlib.MeasureTheory.Integral.Prod

/-! # Schur estimates and support for kernel products -/

noncomputable section
open MeasureTheory Function
open scoped ENNReal Classical

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:103-115
Tonelli bounds each row and column of a composition on an arbitrary
s-finite measure space. The Bochner integral is zero at divergent pairs. -/
theorem schurProductBound {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {F G : X → X → ℂ} (hf : Measurable (uncurry F)) (hg : Measurable (uncurry G))
    {a b : ℝ≥0∞}
    (fr : ∀ z, (∫⁻ x, ‖F z x‖ₑ ∂μ) ≤ a) (fc : ∀ w, (∫⁻ x, ‖F x w‖ₑ ∂μ) ≤ a)
    (gr : ∀ z, (∫⁻ x, ‖G z x‖ₑ ∂μ) ≤ b) (gc : ∀ w, (∫⁻ x, ‖G x w‖ₑ ∂μ) ≤ b) :
    (∀ z, (∫⁻ w, ‖∫ x, F z x * G x w ∂μ‖ₑ ∂μ) ≤ a * b) ∧
    (∀ w, (∫⁻ z, ‖∫ x, F z x * G x w ∂μ‖ₑ ∂μ) ≤ a * b) := by
  constructor
  · intro z
    have hm : Measurable (uncurry (fun w x => ‖F z x * G x w‖ₑ)) :=
      ((hf.comp (measurable_const.prodMk measurable_snd)).mul (hg.comp measurable_swap)).enorm
    refine (lintegral_mono (fun w => enorm_integral_le_lintegral_enorm
      (μ := μ) (fun x => F z x * G x w))).trans ?_
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc
      _ ≤ ∫⁻ x, ‖F z x‖ₑ * b ∂μ := by
        apply lintegral_mono
        intro x
        simp only [enorm_mul]
        rw [lintegral_const_mul' _ _ (by finiteness)]
        exact mul_le_mul_of_nonneg_left (gr x) zero_le
      _ ≤ _ := by
        rw [lintegral_mul_const b (show Measurable (F z) from
          hf.comp (measurable_const.prodMk measurable_id)).enorm]
        exact mul_le_mul_of_nonneg_right (fr z) zero_le
  · intro w
    have hm : Measurable (uncurry (fun z x => ‖F z x * G x w‖ₑ)) :=
      (hf.mul (hg.comp (measurable_snd.prodMk measurable_const))).enorm
    refine (lintegral_mono (fun z => enorm_integral_le_lintegral_enorm
      (μ := μ) (fun x => F z x * G x w))).trans ?_
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc
      _ ≤ ∫⁻ x, a * ‖G x w‖ₑ ∂μ := by
        apply lintegral_mono
        intro x
        simp only [enorm_mul]
        rw [lintegral_mul_const' _ _ (by finiteness)]
        exact mul_le_mul_of_nonneg_right (fc x) zero_le
      _ ≤ _ := by
        rw [lintegral_const_mul a (show Measurable (fun x => G x w) from
          hg.comp (measurable_id.prodMk measurable_const)).enorm]
        exact mul_le_mul_of_nonneg_left (gc w) zero_le

/-- PAPER: Main Axler Zheng.tex:103-115
Normalized area on the disk, written on its subtype. -/
abbrev diskMeasure : Measure D := dA.comap (Subtype.val : D → ℂ)

/-- PAPER: Main Axler Zheng.tex:103-115
Finiteness for Tonelli on the disk. -/
theorem diskMeasureFinite : IsFiniteMeasure diskMeasure := by
  let : IsFiniteMeasure dA := by
    constructor
    rw [dA, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, D,
      Complex.volume_ball]
    finiteness
  unfold diskMeasure
  infer_instance

/-- PAPER: Main Axler Zheng.tex:111-115
Composition using the chosen pointwise representatives. -/
def kernelProduct (F G : D → D → ℂ) (z w : D) : ℂ :=
  ∫ x, F z x * G x w ∂diskMeasure

/-- PAPER: Main Axler Zheng.tex:111-115
Kernel composition preserves the product bound on both sections. -/
theorem SchurBound.product {F G : D → D → ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hf : Measurable (uncurry F)) (hg : Measurable (uncurry G))
    (hF : SchurBound F a) (hG : SchurBound G b) :
    SchurBound (kernelProduct F G) (a * b) := by
  let _ := diskMeasureFinite
  unfold SchurBound
  rw [ENNReal.ofReal_mul ha]
  exact schurProductBound (μ := diskMeasure) hf hg hF.1 hF.2 hG.1 hG.2

/-- PAPER: Main Axler Zheng.tex:111-115
Joint measurability of the chosen composition. -/
theorem kernelProduct_measurable {F G : D → D → ℂ}
    (hf : Measurable (uncurry F)) (hg : Measurable (uncurry G)) :
    Measurable (uncurry (kernelProduct F G)) := by
  let _ := diskMeasureFinite
  have hm : Measurable (fun p : (D × D) × D => F p.1.1 p.2 * G p.2 p.1.2) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hg.comp (measurable_snd.prodMk measurable_fst.snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := diskMeasure)).measurable

/-- PAPER: Main Axler Zheng.tex:266-283,301-314
For L² rows and columns the product is absolutely integrable, even after
restricting either factor to a measurable section. -/
theorem integrable_kernel_sections {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Integrable (fun x => s.indicator f x * t.indicator g x) μ :=
  (hf.indicator hs.nullMeasurableSet).integrable_mul (hg.indicator ht.nullMeasurableSet)

/-- PAPER: Main Axler Zheng.tex:124-127,255-265
The localization region is symmetric. -/
theorem nearScale_symm {ρ : D → ℝ} {R : ℝ} {z w : D}
    (h : nearScale ρ R z w) : nearScale ρ R w z := by
  unfold nearScale at *
  rwa [norm_sub_rev, min_comm]

/-- PAPER: Main Axler Zheng.tex:255-265
Two steps at radius R have radius at most R(2+LR). -/
theorem nearScale_comp {ρ : D → ℝ} {L R : ℝ} (hL : 0 < L)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hR : 0 < R)
    {z x w : D} (hf : nearScale ρ R z x) (hg : nearScale ρ R x w) :
    nearScale ρ (R * (2 + L * R)) z w := by
  have aux (a b c : D) (h : nearScale ρ R a b) (k : nearScale ρ R b c) :
      ‖a.val - c.val‖ ≤ R * (2 + L * R) * ρ a := by
    have hab := h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le)
    have hbc := k.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le)
    have hb : ρ b ≤ ρ a + L * (R * ρ a) := by
      have ht := (neg_le_abs (ρ a - ρ b)).trans
        ((hlip a b).trans (mul_le_mul_of_nonneg_left hab hL.le))
      linarith
    refine (norm_sub_le_norm_sub_add_norm_sub a.val b.val c.val).trans ?_
    exact (add_le_add hab (hbc.trans (mul_le_mul_of_nonneg_left hb hR.le))).trans
      (by apply le_of_eq; ring)
  unfold nearScale
  rcases le_total (ρ z) (ρ w) with h | h
  · rw [min_eq_left h]
    exact aux z x w hf hg
  · rw [min_eq_right h, norm_sub_rev]
    exact aux w x z (nearScale_symm hg) (nearScale_symm hf)

/-- PAPER: Main Axler Zheng.tex:255-265
The composition of two localized kernels vanishes outside the enlarged region. -/
theorem kernelProduct_support {ρ : D → ℝ} {L R : ℝ} (hL : 0 < L)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hR : 0 < R)
    {F G : D → D → ℂ} (hf : ∀ z x, F z x ≠ 0 → nearScale ρ R z x)
    (hg : ∀ x w, G x w ≠ 0 → nearScale ρ R x w)
    {z w : D} (h : ¬nearScale ρ (R * (2 + L * R)) z w) :
    kernelProduct F G z w = 0 := by
  have he : (fun x => F z x * G x w) = fun _ => 0 := by
    funext x
    by_contra hn
    exact h (nearScale_comp hL hlip hR (hf z x (left_ne_zero_of_mul hn))
      (hg x w (right_ne_zero_of_mul hn)))
  unfold kernelProduct
  rw [he, integral_zero]

end AxlerZhengPaper.Analysis
