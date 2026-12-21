import AxlerZhengPaper.Analysis.SchurComposition

/-! # Stability of the Schur localization condition -/

noncomputable section
open MeasureTheory Function
open scoped ENNReal Classical

namespace AxlerZhengPaper.Analysis

variable {ρ : D → ℝ} {F G : D → D → ℂ} {a b R : ℝ}

/-- PAPER: Main Axler Zheng.tex:224-231
The kernel conditions carried through the finite product and sum inductions. -/
def schurLocalized (ρ : D → ℝ) (F : D → D → ℂ) : Prop :=
  Measurable (uncurry F) ∧ (∃ a : ℝ, 0 < a ∧ SchurBound F a) ∧ schurTailSmall ρ F

/-- PAPER: Main Axler Zheng.tex:232-254
The discarded part of a kernel at radius R. -/
def kernelTail (ρ : D → ℝ) (R : ℝ) (F : D → D → ℂ) (z w : D) :=
  if nearScale ρ R z w then 0 else F z w

/-- PAPER: Main Axler Zheng.tex:232-254
The retained part of a kernel at radius R. -/
def kernelNear (ρ : D → ℝ) (R : ℝ) (F : D → D → ℂ) (z w : D) :=
  if nearScale ρ R z w then F z w else 0

/-- PAPER: Main Axler Zheng.tex:124-127
The scale comparison cuts out a measurable subset of the product. -/
theorem nearScale_measurableSet (hc : Continuous ρ) (R : ℝ) :
    MeasurableSet {p : D × D | nearScale ρ R p.1 p.2} :=
  measurableSet_le (by fun_prop : Measurable (fun p : D × D => ‖p.1.val - p.2.val‖))
    (by fun_prop : Measurable (fun p : D × D => R * min (ρ p.1) (ρ p.2)))

/-- PAPER: Main Axler Zheng.tex:232-254
Discarding a measurable region preserves measurability. -/
theorem kernelTail_measurable (hc : Continuous ρ) (R : ℝ) (hf : Measurable (uncurry F)) :
    Measurable (uncurry (kernelTail ρ R F)) :=
  Measurable.ite (nearScale_measurableSet hc R) measurable_const hf

/-- PAPER: Main Axler Zheng.tex:103-115
Pointwise domination controls both sections. -/
theorem SchurBound.mono_norm (hg : SchurBound G b)
    (h : ∀ z w, ‖F z w‖ₑ ≤ ‖G z w‖ₑ) : SchurBound F b :=
  ⟨fun z => (lintegral_mono (h z)).trans (hg.1 z),
    fun w => (lintegral_mono (fun z => h z w)).trans (hg.2 w)⟩

/-- PAPER: Main Axler Zheng.tex:103-115
Increase a common bound for both sections. -/
theorem SchurBound.weaken (hf : SchurBound F a) (h : a ≤ b) : SchurBound F b :=
  ⟨fun z => (hf.1 z).trans (ENNReal.ofReal_le_ofReal h),
   fun w => (hf.2 w).trans (ENNReal.ofReal_le_ofReal h)⟩

/-- PAPER: Main Axler Zheng.tex:286-300,315-330
Increasing the radius decreases the tail. -/
theorem SchurBound.tail_mono (hp : ∀ z, 0 < ρ z) {r : ℝ}
    (hf : SchurBound (kernelTail ρ r F) a) (hr : r ≤ R) :
    SchurBound (kernelTail ρ R F) a := by
  apply hf.mono_norm
  intro z w
  by_cases h : nearScale ρ r z w
  · have h' : nearScale ρ R z w :=
      h.trans (mul_le_mul_of_nonneg_right hr (le_min (hp z).le (hp w).le))
    simp [kernelTail, h, h']
  · unfold kernelTail
    rw [ite_eq_right h]
    split <;> simp

/-- PAPER: Main Axler Zheng.tex:103-115,328-331
Subadditivity for the row and column bounds. -/
theorem SchurBound.plus (hf : Measurable (uncurry F)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : SchurBound F a) (hG : SchurBound G b) :
    SchurBound (fun z w => F z w + G z w) (a + b) := by
  have aux (f g : D → ℂ) (hm : Measurable f)
      (h : (∫⁻ x, ‖f x‖ₑ ∂diskMeasure) ≤ ENNReal.ofReal a)
      (k : (∫⁻ x, ‖g x‖ₑ ∂diskMeasure) ≤ ENNReal.ofReal b) :
      (∫⁻ x, ‖f x + g x‖ₑ ∂diskMeasure) ≤ ENNReal.ofReal (a + b) := by
    refine (lintegral_mono (fun x => enorm_add_le (f x) (g x))).trans ?_
    rw [lintegral_add_left hm.enorm, ENNReal.ofReal_add ha hb]
    exact add_le_add h k
  exact ⟨fun z => aux (F z) (G z) (hf.comp (measurable_const.prodMk measurable_id))
      (hF.1 z) (hG.1 z),
    fun w => aux (fun z => F z w) (fun z => G z w)
      (hf.comp (measurable_id.prodMk measurable_const)) (hF.2 w) (hG.2 w)⟩

/-- PAPER: Main Axler Zheng.tex:115-118
Bounded multiplication in the first variable. -/
theorem SchurBound.left_mul (hF : SchurBound F a) {p : D → ℂ}
    (hb : 0 ≤ b) (hp : ∀ z, ‖p z‖ ≤ b) :
    SchurBound (fun z w => p z * F z w) (b * a) := by
  have aux (f g : D → ℂ) (h : ∀ x, ‖g x‖ ≤ b)
      (k : (∫⁻ x, ‖f x‖ₑ ∂diskMeasure) ≤ ENNReal.ofReal a) :
      (∫⁻ x, ‖g x * f x‖ₑ ∂diskMeasure) ≤ ENNReal.ofReal (b * a) := by
    refine le_trans (lintegral_mono (g := fun x => ENNReal.ofReal b * ‖f x‖ₑ) ?_) ?_
    · intro x
      dsimp only
      rw [enorm_mul, ← ofReal_norm]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (h x)) zero_le
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hb]
      exact mul_le_mul_of_nonneg_left k zero_le
  exact ⟨fun z => aux (F z) (fun _ => p z) (fun _ => hp z) (hF.1 z),
    fun w => aux (fun z => F z w) p hp (hF.2 w)⟩

/-- PAPER: Main Axler Zheng.tex:115-118,274-295
A bounded symbol preserves localization. -/
theorem schurLocalized.left_mul (hF : schurLocalized ρ F) {p : D → ℂ}
    (hm : Measurable p) (hb : 0 < b) (hp : ∀ z, ‖p z‖ ≤ b) :
    schurLocalized ρ (fun z w => p z * F z w) := by
  obtain ⟨hf, ⟨a, ha, hf'⟩, ht⟩ := hF
  refine ⟨(hm.comp measurable_fst).mul hf, ⟨_, mul_pos hb ha, hf'.left_mul hb.le hp⟩, ?_⟩
  intro ε hε
  obtain ⟨r, hr, h⟩ := ht (ε / b) (div_pos hε hb)
  refine ⟨r, hr, ?_⟩
  have k := h.left_mul hb.le hp
  rw [mul_div_cancel₀ _ hb.ne'] at k
  simpa only [mul_ite, mul_zero] using k

/-- PAPER: Main Axler Zheng.tex:328-331
The sum uses a common truncation radius for both summands. -/
theorem schurLocalized.plus (hl : L₀ ρ) (hp : ∀ z, 0 < ρ z)
    (hF : schurLocalized ρ F) (hG : schurLocalized ρ G) :
    schurLocalized ρ (fun z w => F z w + G z w) := by
  obtain ⟨hf, ⟨c, hc, H⟩, ht⟩ := hF
  obtain ⟨hg, ⟨d, hd, K⟩, kt⟩ := hG
  refine ⟨hf.add hg, ⟨_, add_pos hc hd, H.plus hf hc.le hd.le K⟩, ?_⟩
  intro ε hε
  have he := half_pos hε
  obtain ⟨r, hr, hu⟩ := ht _ he
  obtain ⟨s, _, hv⟩ := kt _ he
  let t := max r s
  have h₁ : SchurBound (kernelTail ρ t F) (ε / 2) :=
    SchurBound.tail_mono hp (F := F) (r := r) hu (le_max_left _ _)
  have h₂ : SchurBound (kernelTail ρ t G) (ε / 2) :=
    SchurBound.tail_mono hp (F := G) (r := s) hv (le_max_right _ _)
  have h := h₁.plus (kernelTail_measurable (scaleContinuous hl) t hf) he.le he.le h₂
  rw [add_halves] at h
  refine ⟨t, hr.trans_le (le_max_left _ _), h.mono_norm ?_⟩
  intro z w
  by_cases hzw : nearScale ρ t z w <;> simp [kernelTail, hzw]

/-- PAPER: Main Axler Zheng.tex:276-296,310-328
Truncate both factors. The error consists of a discarded first factor
times the full second one, plus the retained first times a discarded second. -/
theorem kernelProduct_split (hc : Continuous ρ) (R : ℝ)
    (hi : ∀ z w, Integrable (fun x => F z x * G x w) diskMeasure) (z w : D) :
    kernelProduct F G z w =
      kernelProduct (kernelTail ρ R F) G z w +
      kernelProduct (kernelNear ρ R F) (kernelTail ρ R G) z w +
      kernelProduct (kernelNear ρ R F) (kernelNear ρ R G) z w := by
  have hz : MeasurableSet {x | nearScale ρ R z x} :=
    (show Measurable (fun x : D => (z, x)) from measurable_const.prodMk measurable_id)
      (nearScale_measurableSet hc R)
  have hw : MeasurableSet {x | nearScale ρ R x w} :=
    (show Measurable (fun x : D => (x, w)) from measurable_id.prodMk measurable_const)
      (nearScale_measurableSet hc R)
  have h₁ : Integrable (fun x => kernelTail ρ R F z x * G x w) diskMeasure := by
    apply ((hi z w).indicator hz.compl).congr
    filter_upwards with x
    by_cases h : nearScale ρ R z x <;> simp [Set.indicator, kernelTail, h]
  have h₂ : Integrable (fun x => kernelNear ρ R F z x * kernelTail ρ R G x w) diskMeasure := by
    apply (((hi z w).indicator hw.compl).indicator hz).congr
    filter_upwards with x
    by_cases h : nearScale ρ R z x <;> by_cases k : nearScale ρ R x w <;>
      simp [Set.indicator, kernelTail, kernelNear, h, k]
  have h₃ : Integrable (fun x => kernelNear ρ R F z x * kernelNear ρ R G x w) diskMeasure := by
    apply (((hi z w).indicator hw).indicator hz).congr
    filter_upwards with x
    by_cases h : nearScale ρ R z x <;> by_cases k : nearScale ρ R x w <;>
      simp [Set.indicator, kernelNear, h, k]
  have h₁₂ : Integrable (fun x => kernelTail ρ R F z x * G x w +
      kernelNear ρ R F z x * kernelTail ρ R G x w) diskMeasure := h₁.add h₂
  unfold kernelProduct
  rw [← integral_add h₁ h₂, ← integral_add h₁₂ h₃]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : nearScale ρ R z x <;> by_cases k : nearScale ρ R x w <;>
    simp [kernelTail, kernelNear, h, k]

/-- PAPER: Main Axler Zheng.tex:255-265,276-300,310-328
The two Schur errors tend to zero at a common radius. The retained
product vanishes outside the enlarged localization region. -/
theorem schurLocalized.product (hl : L₀ ρ) (hp : ∀ z, 0 < ρ z)
    (hF : schurLocalized ρ F) (hG : schurLocalized ρ G)
    (hi : ∀ z w, Integrable (fun x => F z x * G x w) diskMeasure) :
    schurLocalized ρ (kernelProduct F G) := by
  obtain ⟨hf, ⟨c, hc, H⟩, ht⟩ := hF
  obtain ⟨hg, ⟨d, hd, K⟩, kt⟩ := hG
  refine ⟨kernelProduct_measurable hf hg, ⟨_, mul_pos hc hd, H.product hc.le hf hg K⟩, ?_⟩
  intro ε hε
  obtain ⟨L, hL, hlip⟩ := hl.1
  have hcont := scaleContinuous hl
  let a := ε / 2 / d
  let b := ε / 2 / c
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨r, hr, hu⟩ := ht a ha
  obtain ⟨s, _, hv⟩ := kt b hb
  let t := max r s
  have ht' : 0 < t := hr.trans_le (le_max_left _ _)
  have h₁ : SchurBound (kernelTail ρ t F) a :=
    SchurBound.tail_mono hp (F := F) (r := r) hu (le_max_left _ _)
  have h₂ : SchurBound (kernelTail ρ t G) b :=
    SchurBound.tail_mono hp (F := G) (r := s) hv (le_max_right _ _)
  have h₃ : SchurBound (kernelNear ρ t F) c := by
    apply H.mono_norm
    intro z w
    unfold kernelNear
    split <;> simp
  have hm := kernelTail_measurable hcont t hf
  have hn : Measurable (uncurry (kernelNear ρ t F)) :=
    Measurable.ite (nearScale_measurableSet hcont t) hf measurable_const
  have h := (h₁.product ha.le hm hg K).plus (kernelProduct_measurable hm hg)
    (mul_pos ha hd).le (mul_pos hc hb).le
    (h₃.product hc.le hn (kernelTail_measurable hcont t hg) h₂)
  rw [show a * d + c * b = ε by unfold a b; field_simp; ring] at h
  refine ⟨t * (2 + L * t), by positivity, h.mono_norm ?_⟩
  intro z w
  split
  · simp
  · rename_i hout
    have hs (P : D → D → ℂ) (u v : D) (h : kernelNear ρ t P u v ≠ 0) :
        nearScale ρ t u v := by
      by_contra hn'
      exact h (ite_eq_right hn')
    rw [kernelProduct_split hcont t hi z w,
      kernelProduct_support hL hlip ht' (hs F) (hs G) hout, add_zero]

end AxlerZhengPaper.Analysis
