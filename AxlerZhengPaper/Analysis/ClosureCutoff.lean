import AxlerZhengPaper.Analysis.L2Slices
import AxlerZhengPaper.Analysis.ClosureAnnulus

/-! # Contractive localization by normalized disk indicators -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Classical

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:493-502. Normalized area on the entire plane. -/
abbrev planeArea : Measure ℂ := ENNReal.ofReal (1 / Real.pi) • volume

/-- PAPER: Main Axler Zheng.tex:493-502. No truncation at the unit circle. -/
theorem planeArea_ball (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    planeArea (Metric.ball x r) = ENNReal.ofReal (r ^ 2) := by
  rw [planeArea, Measure.smul_apply, smul_eq_mul, Complex.volume_ball,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi)]
  congr 1
  field_simp

/-- PAPER: Main Axler Zheng.tex:493-502. The real window ψ. -/
def diskWindow (ρ : D → ℝ) (R : ℝ) (z : D) : ℂ → ℝ :=
  (Metric.ball z.val (R * ρ z)).indicator (fun _ => (R * ρ z)⁻¹)

/-- PAPER: Main Axler Zheng.tex:493-502. The overlap m. -/
def overlap (ρ : D → ℝ) (R : ℝ) (z w : D) : ℝ :=
  ∫ x, diskWindow ρ R z x * diskWindow ρ R w x ∂planeArea

variable {ρ : D → ℝ} {R : ℝ}

/-- PAPER: Main Axler Zheng.tex:493-502. Joint measurability of the windows. -/
theorem measurable_diskWindow (hl : L₀ ρ) (R : ℝ) :
    Measurable (fun p : ℂ × D => diskWindow ρ R p.2 p.1) := by
  simp only [diskWindow, Set.indicator, Metric.mem_ball]
  exact Measurable.ite (measurableSet_lt
    (measurable_fst.dist measurable_snd.subtype_val)
    (measurable_const.mul ((scaleContinuous hl).measurable.comp measurable_snd)))
    (measurable_const.mul ((scaleContinuous hl).measurable.comp measurable_snd)).inv
    measurable_const

/-- PAPER: Main Axler Zheng.tex:493-502. The windows are nonnegative. -/
theorem diskWindow_nonneg (hp : ∀ z, 0 < ρ z) (hR : 0 < R) (z : D) (x : ℂ) :
    0 ≤ diskWindow ρ R z x :=
  Set.indicator_nonneg (fun _ _ => (inv_pos.mpr (mul_pos hR (hp z))).le) _

/-- PAPER: Main Axler Zheng.tex:493-502. Reduce the product to one indicator. -/
theorem diskWindow_product (ρ : D → ℝ) (R : ℝ) (z w : D) :
    (fun x => diskWindow ρ R z x * diskWindow ρ R w x) =
      (Metric.ball z.val (R * ρ z) ∩ Metric.ball w.val (R * ρ w)).indicator
        (fun _ => (R * ρ z)⁻¹ * (R * ρ w)⁻¹) := by
  funext x
  simp only [diskWindow, Set.indicator, Set.mem_inter_iff]
  split_ifs <;> simp_all

/-- PAPER: Main Axler Zheng.tex:493-517. The product is integrable. -/
theorem integrable_diskWindow_product (hp : ∀ z, 0 < ρ z) (hR : 0 < R) (z w : D) :
    Integrable (fun x => diskWindow ρ R z x * diskWindow ρ R w x) planeArea := by
  rw [diskWindow_product, integrable_indicator_iff (measurableSet_ball.inter measurableSet_ball)]
  refine integrableOn_const ?_
  exact ((measure_mono Set.inter_subset_left).trans_lt
    ((planeArea_ball z.val (mul_pos hR (hp z)).le).trans_lt ENNReal.ofReal_lt_top)).ne

/-- PAPER: Main Axler Zheng.tex:493-502. Explicit intersection formula. -/
theorem overlap_eq (ρ : D → ℝ) (R : ℝ) (z w : D) :
    overlap ρ R z w =
      planeArea.real (Metric.ball z.val (R * ρ z) ∩ Metric.ball w.val (R * ρ w)) /
        ((R * ρ z) * (R * ρ w)) := by
  rw [overlap, diskWindow_product, integral_indicator_const _
    (measurableSet_ball.inter measurableSet_ball), smul_eq_mul, div_eq_mul_inv, mul_inv (R * ρ z) (R * ρ w)]

/-- PAPER: Main Axler Zheng.tex:493-502. Unit L² normalization. -/
theorem overlap_self (hp : ∀ z, 0 < ρ z) (hR : 0 < R) (z : D) :
    overlap ρ R z z = 1 := by
  rw [overlap_eq, Set.inter_self, Measure.real, planeArea_ball _ (mul_pos hR (hp z)).le,
    ENNReal.toReal_ofReal (sq_nonneg _), sq, div_self (mul_pos (mul_pos hR (hp z))
      (mul_pos hR (hp z))).ne']

/-- PAPER: Main Axler Zheng.tex:493-502. The normalized overlap is in [0,1]. -/
theorem overlap_bounds (hp : ∀ z, 0 < ρ z) (hR : 0 < R) (z w : D) :
    0 ≤ overlap ρ R z w ∧ overlap ρ R z w ≤ 1 := by
  refine ⟨integral_nonneg fun x => mul_nonneg (diskWindow_nonneg hp hR z x)
    (diskWindow_nonneg hp hR w x), ?_⟩
  have hi := integrable_diskWindow_product hp hR
  have h := integral_mono ((hi z w).add (hi z w)) ((hi z z).add (hi w w)) (by
    intro x
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (diskWindow ρ R z x - diskWindow ρ R w x)])
  simp only [Pi.add_apply] at h
  rw [integral_add (hi z w) (hi z w), integral_add (hi z z) (hi w w)] at h
  change overlap ρ R z w + overlap ρ R z w ≤ overlap ρ R z z + overlap ρ R w w at h
  rw [overlap_self hp hR, overlap_self hp hR] at h
  linarith

/-- PAPER: Main Axler Zheng.tex:493-517. Tonelli and the overlap formula. -/
theorem window_mass (hp : ∀ z, 0 < ρ z) (hR : 0 < R) (z w : D) :
    ∫⁻ x, ENNReal.ofReal (diskWindow ρ R z x * diskWindow ρ R w x) ∂planeArea =
      ENNReal.ofReal (overlap ρ R z w) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_diskWindow_product hp hR z w)
    (Eventually.of_forall fun x => mul_nonneg (diskWindow_nonneg hp hR z x)
      (diskWindow_nonneg hp hR w x))).symm

/-- PAPER: Main Axler Zheng.tex:500-506. The Hilbert space of slices. -/
abbrev WindowL2 := Lp DiskL2 2 planeArea

/-- PAPER: Main Axler Zheng.tex:500-506. J acting on one L² vector. -/
theorem exists_window_vector (hl : L₀ ρ) (hp : ∀ z, 0 < ρ z) (hR : 0 < R) (f : DiskL2) :
    ∃ g : WindowL2, (∀ᵐ x ∂planeArea, ∀ᵐ z ∂diskMeasure,
      g x z = (diskWindow ρ R z x : ℂ) * f z) ∧ ‖g‖ = ‖f‖ := by
  let _ := diskMeasureFinite
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let m := Lp.aestronglyMeasurable f
  let F := fun (x : ℂ) (z : D) => (diskWindow ρ R z x : ℂ) * m.mk f z
  have hm : Measurable (Function.uncurry F) :=
    (measurable_diskWindow hl R).complex_ofReal.mul (m.measurable_mk.comp measurable_snd)
  have he : (∫⁻ x, ∫⁻ z, ‖F x z‖ₑ ^ 2 ∂diskMeasure ∂planeArea) = ‖f‖ₑ ^ 2 := by
    rw [lintegral_lintegral_swap (hm.enorm.pow_const (2 : ℕ)).aemeasurable,
      ← lintegral_enorm_sq_L2]
    apply lintegral_congr_ae
    filter_upwards [m.ae_eq_mk] with z hz
    have eq (x) : ‖F x z‖ₑ ^ 2 = ENNReal.ofReal
        (diskWindow ρ R z x * diskWindow ρ R z x) * ‖f z‖ₑ ^ 2 := by
      unfold F
      rw [← hz, enorm_mul, mul_pow, ← ofReal_norm (diskWindow ρ R z x : ℂ),
        Complex.norm_real, Real.norm_of_nonneg (diskWindow_nonneg hp hR z x),
        ENNReal.ofReal_mul (diskWindow_nonneg hp hR z x), sq]
    simp_rw [eq]
    rw [lintegral_mul_const' _ _ (by finiteness), window_mass hp hR, overlap_self hp hR,
      ENNReal.ofReal_one, one_mul]
  obtain ⟨g, hg, hn⟩ := exists_L2_slices hm (he.trans_lt (by finiteness))
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [hg] with x hx
    filter_upwards [hx, m.ae_eq_mk] with z hz hz'
    simp only [hz, F, hz']
  · have h := congrArg ENNReal.toReal (hn.trans he)
    simp only [ENNReal.toReal_pow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h
    nlinarith [norm_nonneg g, norm_nonneg f]

/-- PAPER: Main Axler Zheng.tex:500-506. J as a linear isometry. -/
theorem exists_window_isometry (hl : L₀ ρ) (hp : ∀ z, 0 < ρ z) (hR : 0 < R) :
    ∃ J : DiskL2 →ₗᵢ[ℂ] WindowL2, ∀ f, ∀ᵐ x ∂planeArea, ∀ᵐ z ∂diskMeasure,
      J f x z = (diskWindow ρ R z x : ℂ) * f z := by
  choose J hJ hn using exists_window_vector hl hp hR
  refine ⟨{ toFun := J, map_add' := ?_, map_smul' := ?_, norm_map' := hn }, hJ⟩
  · intro f g
    apply Lp.ext
    filter_upwards [hJ (f + g), hJ f, hJ g, Lp.coeFn_add (J f) (J g)] with x ha hf hg h
    rw [h, Pi.add_apply]
    apply Lp.ext
    filter_upwards [ha, hf, hg, Lp.coeFn_add f g, Lp.coeFn_add (J f x) (J g x)]
      with z ha' hf' hg' he he'
    rw [ha', he', Pi.add_apply, he, Pi.add_apply, hf', hg', mul_add]
  · intro c f
    apply Lp.ext
    filter_upwards [hJ (c • f), hJ f, Lp.coeFn_smul c (J f)] with x ha hf h
    rw [RingHom.id_apply, h, Pi.smul_apply]
    apply Lp.ext
    filter_upwards [ha, hf, Lp.coeFn_smul c f, Lp.coeFn_smul c (J f x)] with z ha' hf' he he'
    rw [ha', he', Pi.smul_apply, he, Pi.smul_apply, hf', smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- PAPER: Main Axler Zheng.tex:500-506. The cutoff Φ is a linear compression
of the operator acting on each slice. -/
def windowCutoff (J : DiskL2 →ₗᵢ[ℂ] WindowL2) :
    (DiskL2 →L[ℂ] DiskL2) →ₗ[ℂ] (DiskL2 →L[ℂ] DiskL2) where
  toFun X := (adjoint J.toContinuousLinearMap).comp
    ((X.compLpL 2 planeArea).comp J.toContinuousLinearMap)
  map_add' X Y := by ext1 f; simp [add_compLpL]
  map_smul' c X := by ext1 f; simp [smul_compLpL]

/-- PAPER: Main Axler Zheng.tex:500-506. Contractivity is independent of R. -/
theorem windowCutoff_bound (J : DiskL2 →ₗᵢ[ℂ] WindowL2) (X : DiskL2 →L[ℂ] DiskL2) :
    ‖windowCutoff J X‖ ≤ ‖X‖ := by
  have hJ : ‖J.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one (fun f => by simp)
  have ha : ‖adjoint J.toContinuousLinearMap‖ ≤ 1 := by simpa using hJ
  apply opNorm_le_bound _ (norm_nonneg _)
  intro f
  refine (le_of_opNorm_le _ ha _).trans ?_
  simpa using (le_of_opNorm_le _ (X.norm_compLpL_le (p := 2) (μ := planeArea)) (J f))

#print axioms planeArea_ball
#print axioms measurable_diskWindow
#print axioms diskWindow_nonneg
#print axioms diskWindow_product
#print axioms integrable_diskWindow_product
#print axioms overlap_eq
#print axioms overlap_self
#print axioms overlap_bounds
#print axioms window_mass
#print axioms exists_window_vector
#print axioms exists_window_isometry
#print axioms windowCutoff
#print axioms windowCutoff_bound

end AxlerZhengPaper.Analysis
