import AxlerZhengPaper.Analysis.SchurTest
import AxlerZhengPaper.Analysis.BoundedKernelCompact
import AxlerZhengPaper.Model.Prelude
import AxlerZhengPaper.Analysis.BergmanEvaluation
import AxlerZhengPaper.Analysis.WeightedDiskEmbedding
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Localization and compact approximation

The kernel estimates use normalized area on the disk and the inner product
linear in the second variable. Bounds on rows and columns use nonnegative
integrals so that a divergent integral cannot satisfy a finite bound.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:54-59 -/
def ScaleFor (Q : ℂ → ℝ) (ρ : D → ℝ) : Prop :=
  (∀ z, 0 < ρ z) ∧ L₀ ρ ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : D,
      c * ρ z ≤ 1 / Real.sqrt (Laplacian.laplacian Q z.val) ∧
      1 / Real.sqrt (Laplacian.laplacian Q z.val) ≤ C * ρ z

/-- PAPER: Main Axler Zheng.tex:120-123 -/
def weightedOpKernel (Q : ℂ → ℝ) (S : H Q →L[ℂ] H Q) (z w : D) : ℂ :=
  (Real.exp (-Q z.val) * Real.exp (-Q w.val) : ℝ) • inner ℂ (K Q z) (S (K Q w))

/-- PAPER: Main Axler Zheng.tex:124-127 -/
def nearScale (ρ : D → ℝ) (R : ℝ) (z w : D) : Prop :=
  ‖z.val - w.val‖ ≤ R * min (ρ z) (ρ w)

/-- PAPER: Main Axler Zheng.tex:103-110 -/
def SchurBound (F : D → D → ℂ) (c : ℝ) : Prop :=
  (∀ z, (∫⁻ w, ‖F z w‖ₑ ∂(dA.comap (Subtype.val : D → ℂ))) ≤ ENNReal.ofReal c) ∧
  (∀ w, (∫⁻ z, ‖F z w‖ₑ ∂(dA.comap (Subtype.val : D → ℂ))) ≤ ENNReal.ofReal c)

/-- PAPER: Main Axler Zheng.tex:335-339
The regions increase in the radius, so one radius for each tolerance suffices. -/
def schurTailSmall (ρ : D → ℝ) (F : D → D → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    SchurBound (fun z w => if nearScale ρ R z w then 0 else F z w) ε

/-- PAPER: Main Axler Zheng.tex:131-137 -/
def localPairDecay (Q : ℂ → ℝ) (ρ : D → ℝ) (S : H Q →L[ℂ] H Q) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    ∀ a b : D, t < ‖a.val‖ → ‖b.val - a.val‖ ≤ R * ρ a →
      ‖inner ℂ (k Q b) (S (k Q a))‖ ≤ δ

/-- PAPER: Main Axler Zheng.tex:370
Normalized area of a disk section is bounded by the squared radius. -/
theorem scaleDiskArea (z : D) {s : ℝ} (hs : 0 ≤ s) :
    dA.comap (Subtype.val : D → ℂ) {w | ‖w.val - z.val‖ ≤ s} ≤ ENNReal.ofReal (s ^ 2) := by
  have he := MeasurableEmbedding.subtype_coe (show MeasurableSet D from measurableSet_ball)
  rw [he.comap_apply, dA, Measure.smul_apply, smul_eq_mul]
  have hsub : (Subtype.val : D → ℂ) '' {w | ‖w.val - z.val‖ ≤ s} ⊆
      Metric.closedBall z.val s := by
    rintro _ ⟨w, hw, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm]
  refine le_trans (b := ENNReal.ofReal (1 / Real.pi) * volume (Metric.closedBall z.val s)) ?_ ?_
  · exact mul_le_mul_of_nonneg_left ((Measure.restrict_le_self _).trans (measure_mono hsub)) zero_le
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi)]
  apply le_of_eq
  congr 1
  field_simp

/-- PAPER: Main Axler Zheng.tex:366-377
A section of the near-diagonal kernel with numerator bounded by A. -/
theorem nearRowEstimate {ρ : D → ℝ} (hp : ∀ z, 0 < ρ z)
    {L R A : ℝ} (hL : 0 < L) (hR : 0 < R) (hA : 0 ≤ A)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖)
    (z : D) (f : D → ℂ)
    (hf : ∀ w, f w ≠ 0 → nearScale ρ R z w ∧ ‖f w‖ ≤ A / (ρ z * ρ w)) :
    (∫⁻ w, ‖f w‖ₑ ∂(dA.comap (Subtype.val : D → ℂ))) ≤
      ENNReal.ofReal (A * (1 + L * R) * R ^ 2) := by
  have hz := hp z
  let s := {w : D | ‖w.val - z.val‖ ≤ R * ρ z}
  let c := A * (1 + L * R) / ρ z ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  refine le_trans (lintegral_mono (g := s.indicator (fun _ => ENNReal.ofReal c)) ?_) ?_
  · intro w
    by_cases hw : f w = 0
    · simp [hw]
    obtain ⟨hnear, hbound⟩ := hf w hw
    have hmem : w ∈ s := by
      change ‖w.val - z.val‖ ≤ _
      rw [norm_sub_rev]
      exact hnear.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le)
    rw [Set.indicator_of_mem hmem]
    change ‖f w‖ₑ ≤ ENNReal.ofReal c
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hd := hnear.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le)
    have hcmp : ρ z ≤ (1 + L * R) * ρ w := by
      have h := (le_abs_self _).trans ((hlip z w).trans (mul_le_mul_of_nonneg_left hd hL.le))
      linarith
    refine hbound.trans ?_
    have hw' := hp w
    unfold c
    field_simp
    rw [mul_assoc A (ρ w), mul_comm (ρ w)]
    exact mul_le_mul_of_nonneg_left hcmp hA
  · refine (lintegral_indicator_const_le s _).trans ?_
    refine (mul_le_mul_of_nonneg_left (scaleDiskArea z (mul_pos hR hz).le) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul hc]
    apply le_of_eq
    congr 1
    unfold c
    field_simp

/-- PAPER: Main Axler Zheng.tex:352-355
Only the upper diagonal estimate is needed for this direction. -/
theorem weightedOpKernelBound {Q : ℂ → ℝ} {ρ : D → ℝ} {C : ℝ}
    (hdiag : ∀ z : D, Real.exp (-Q z.val) * ‖K Q z‖ ≤ C / ρ z)
    (S : H Q →L[ℂ] H Q) (z w : D) {δ : ℝ}
    (hpair : ‖inner ℂ (k Q z) (S (k Q w))‖ ≤ δ) :
    ‖weightedOpKernel Q S z w‖ ≤ C ^ 2 * δ / (ρ z * ρ w) := by
  have hk (a : D) : K Q a = ‖K Q a‖ • k Q a := by
    by_cases ha : K Q a = 0
    · simp [ha]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr ha) _).symm
  have hi : inner ℂ (K Q z) (S (K Q w)) =
      ‖K Q z‖ • ‖K Q w‖ • inner ℂ (k Q z) (S (k Q w)) := by
    conv_lhs => rw [hk z, hk w]
    rw [LinearMapClass.map_smul_of_tower, inner_smul_left_eq_smul (𝕜 := ℂ) (k Q z) _ ‖K Q z‖,
      inner_smul_right_eq_smul (𝕜 := ℂ) (k Q z) (S (k Q w)) ‖K Q w‖]
  rw [weightedOpKernel, hi, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg
    (by positivity : 0 ≤ Real.exp (-Q z.val) * Real.exp (-Q w.val)), norm_norm, norm_norm]
  have hnonneg (a : D) : 0 ≤ Real.exp (-Q a.val) * ‖K Q a‖ := by positivity
  calc
    _ = (Real.exp (-Q z.val) * ‖K Q z‖) * (Real.exp (-Q w.val) * ‖K Q w‖) *
        ‖inner ℂ (k Q z) (S (k Q w))‖ := by ring
    _ ≤ C / ρ z * (C / ρ w) * δ := by
      have hb := mul_le_mul (hdiag z) (hdiag w) (hnonneg w) ((hnonneg z).trans (hdiag z))
      exact mul_le_mul hb hpair (norm_nonneg _) ((mul_nonneg (hnonneg z) (hnonneg w)).trans hb)
    _ = _ := by rw [div_mul_div_comm, div_mul_eq_mul_div, sq]

/-- PAPER: Main Axler Zheng.tex:381-385 -/
def boundarySlice (ρ : D → ℝ) (F : D → D → ℂ) (R r : ℝ) (z w : D) : ℂ :=
  if nearScale ρ R z w ∧ (r < ‖z.val‖ ∨ r < ‖w.val‖) then F z w else 0

/-- PAPER: Main Axler Zheng.tex:386-393
The second point is close to the boundary whichever point exceeds the cutoff. -/
theorem scaleBoundaryPair {ρ : D → ℝ} (hρ : BoundaryZero ρ)
    {R t : ℝ} (hR : 0 < R) (ht : t < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z w : D, nearScale ρ R z w →
      (r < ‖z.val‖ ∨ r < ‖w.val‖) → t < ‖w.val‖ := by
  obtain ⟨s, hs, hs1, hb⟩ := hρ ((1 - t) / 2 / R) (div_pos (half_pos (sub_pos.mpr ht)) hR)
  refine ⟨max s ((1 + t) / 2), lt_max_of_lt_left hs, max_lt hs1 (by linarith), ?_⟩
  intro z w hnear h
  rcases h with hz | hw
  · have he := hb z ((le_max_left _ _).trans_lt hz)
    have hh := (lt_div_iff₀ hR).mp (show ρ z < (1 - t) / 2 / R by
      exact (le_abs_self _).trans_lt (by rwa [Real.norm_eq_abs] at he))
    have hd := hnear.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le)
    linarith [norm_sub_norm_le z.val w.val, (le_max_right _ _).trans_lt hz]
  · linarith [(le_max_right _ _).trans_lt hw]

/-- PAPER: Main Axler Zheng.tex:381-398
At fixed radius the part of the near-diagonal kernel outside a compact square
has arbitrarily small row and column integrals. -/
theorem nearBoundaryEstimate {Q : ℂ → ℝ} {ρ : D → ℝ} {S : H Q →L[ℂ] H Q}
    (hscale : ScaleFor Q ρ) (hlocal : localPairDecay Q ρ S)
    {C : ℝ} (hC : 0 < C) (hdiag : ∀ z : D, Real.exp (-Q z.val) * ‖K Q z‖ ≤ C / ρ z)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ SchurBound (boundarySlice ρ (weightedOpKernel Q S) R r) ε := by
  obtain ⟨hp, ⟨⟨L, hL, hlip⟩, hb, _⟩, _⟩ := hscale
  let δ := ε / (C ^ 2 * (1 + L * R) * R ^ 2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t, _, ht, hpair⟩ := hlocal R hR δ hδ
  obtain ⟨r, hr, hr1, hclose⟩ := scaleBoundaryPair hb hR ht
  let F := boundarySlice ρ (weightedOpKernel Q S) R r
  have hF (z w : D) (hne : F z w ≠ 0) :
      nearScale ρ R z w ∧ ‖F z w‖ ≤ C ^ 2 * δ / (ρ z * ρ w) := by
    unfold F boundarySlice at hne ⊢
    split at hne
    · rename_i h
      rw [if_pos h]
      exact ⟨h.1, weightedOpKernelBound hdiag S z w
        (hpair w z (hclose z w h.1 h.2)
          (h.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le)))⟩
    · exact False.elim (hne rfl)
  have heq : C ^ 2 * δ * (1 + L * R) * R ^ 2 = ε := by
    unfold δ
    field_simp
  refine ⟨r, hr, hr1, ?_⟩
  rw [← heq]
  have hA : 0 ≤ C ^ 2 * δ := by positivity
  constructor
  · exact fun z => nearRowEstimate hp hL hR hA hlip z (F z) (hF z)
  · intro w
    apply nearRowEstimate hp hL hR hA hlip w (fun z => F z w)
    intro z hne
    obtain ⟨hd, hbound⟩ := hF z w hne
    rw [nearScale, norm_sub_rev, min_comm, mul_comm (ρ w)]
    exact ⟨hd, hbound⟩

/-- PAPER: Main Axler Zheng.tex:400-405 -/
def interiorSlice (ρ : D → ℝ) (F : D → D → ℂ) (R r : ℝ) (z w : D) : ℂ :=
  if nearScale ρ R z w ∧ ‖z.val‖ ≤ r ∧ ‖w.val‖ ≤ r then F z w else 0

/-- PAPER: Main Axler Zheng.tex:410-414 -/
theorem kernelSplit (ρ : D → ℝ) (F : D → D → ℂ) (R r : ℝ) (z w : D) :
    F z w - interiorSlice ρ F R r z w =
      (if nearScale ρ R z w then 0 else F z w) + boundarySlice ρ F R r z w := by
  unfold interiorSlice boundarySlice
  by_cases h : nearScale ρ R z w
  · by_cases hz : ‖z.val‖ ≤ r
    · by_cases hw : ‖w.val‖ ≤ r <;> simp [h, hz, hw, ← not_le]
    · simp [h, hz, ← not_le]
  · simp [h]

/-- INTERNAL: L² for normalized area, using the disk subtype as the domain.
TEXLINE: Main Axler Zheng.tex:343-344 -/
abbrev DiskL2 := Lp ℂ 2 (dA.comap (Subtype.val : D → ℂ))

/-- INTERNAL: Record both absolute convergence and the pointwise representation
needed to subtract two integral operators.
TEXLINE: Main Axler Zheng.tex:344-352 -/
def representsKernel (A : DiskL2 →L[ℂ] DiskL2) (F : D → D → ℂ) : Prop :=
  Measurable (Function.uncurry F) ∧ ∀ f : DiskL2,
    ∀ᵐ z ∂(dA.comap (Subtype.val : D → ℂ)),
      Integrable (fun w => F z w * f w) (dA.comap (Subtype.val : D → ℂ)) ∧
      A f z = ∫ w, F z w * f w ∂(dA.comap (Subtype.val : D → ℂ))

/-- PAPER: Main Axler Zheng.tex:400-410
Bounded measurable kernels on the disk give compact operators. -/
theorem boundedKernelDiskCompact (F : D → D → ℂ) (hm : Measurable (Function.uncurry F))
    (hb : ∃ M : ℝ, ∀ z w, ‖F z w‖ ≤ M) :
    ∃ B : DiskL2 →L[ℂ] DiskL2, IsCompactOperator B ∧ representsKernel B F := by
  let : IsFiniteMeasure dA := by
    constructor
    rw [dA, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, D,
      Complex.volume_ball]
    finiteness
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨B, hB, he⟩ :=
    boundedKernelL2Compact (μ := dA.comap (Subtype.val : D → ℂ)) F hm hb
  exact ⟨B, hB, hm, he⟩

/-- PAPER: Main Axler Zheng.tex:410-418
The Schur estimate for the difference of two integral operators. -/
theorem kernelDifference {A B : DiskL2 →L[ℂ] DiskL2} {F G : D → D → ℂ}
    (ha : representsKernel A F) (hb : representsKernel B G)
    {c : ℝ} (hc : 0 ≤ c) (h : SchurBound (fun z w => F z w - G z w) c) :
    ‖A - B‖ ≤ c := by
  let : IsFiniteMeasure dA := by
    constructor
    rw [dA, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, D,
      Complex.volume_ball]
    finiteness
  refine schurTestL2 (F := fun z w => F z w - G z w) (ha.1.sub hb.1) hc h.1 h.2 _ ?_
  intro f
  rw [ContinuousLinearMap.sub_apply]
  filter_upwards [ha.2 f, hb.2 f, Lp.coeFn_sub (A f) (B f)] with z hA hB hsub
  rw [hsub, Pi.sub_apply, hA.2, hB.2, ← integral_sub hA.1 hB.1]
  simp only [sub_mul]

/-- PAPER: Main Axler Zheng.tex:59-62 -/
theorem scaleContinuous {ρ : D → ℝ} (hl : L₀ ρ) : Continuous ρ := by
  obtain ⟨L, hL, h⟩ := hl.1
  apply LipschitzWith.continuous (K := ⟨L, hL.le⟩)
  refine (lipschitzWith_iff_dist_le_mul (f := ρ) (K := ⟨L, hL.le⟩)).mpr ?_
  intro z w
  rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
  exact h z w

/-- PAPER: Main Axler Zheng.tex:410-418
Add the bounds for the far and near parts of the truncation error. -/
theorem schurSplit {ρ : D → ℝ} (hl : L₀ ρ) {F : D → D → ℂ}
    (hm : Measurable (Function.uncurry F)) {R r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfar : SchurBound (fun z w => if nearScale ρ R z w then 0 else F z w) a)
    (hnear : SchurBound (boundarySlice ρ F R r) b) :
    SchurBound (fun z w => F z w - interiorSlice ρ F R r z w) (a + b) := by
  have hρ := scaleContinuous hl
  let G := fun z w => if nearScale ρ R z w then (0 : ℂ) else F z w
  have hG : Measurable (Function.uncurry G) := by
    apply Measurable.ite _ measurable_const hm
    exact measurableSet_le (by fun_prop : Measurable (fun p : D × D => ‖p.1.val - p.2.val‖))
      (by fun_prop : Measurable (fun p : D × D => R * min (ρ p.1) (ρ p.2)))
  let μ := dA.comap (Subtype.val : D → ℂ)
  have aux (u v : D → ℂ) (hu : Measurable u) (hu' : (∫⁻ x, ‖u x‖ₑ ∂μ) ≤ ENNReal.ofReal a)
      (hv' : (∫⁻ x, ‖v x‖ₑ ∂μ) ≤ ENNReal.ofReal b) :
      (∫⁻ x, ‖u x + v x‖ₑ ∂μ) ≤ ENNReal.ofReal (a + b) := by
    refine le_trans (lintegral_mono (fun x => enorm_add_le (u x) (v x))) ?_
    rw [lintegral_add_left hu.enorm, ENNReal.ofReal_add ha hb]
    exact add_le_add hu' hv'
  simp only [SchurBound, kernelSplit]
  constructor
  · intro z
    exact aux (G z) _ (hG.comp (measurable_const.prodMk measurable_id)) (hfar.1 z) (hnear.1 z)
  · intro w
    exact aux (fun z => G z w) _ (hG.comp (measurable_id.prodMk measurable_const))
      (hfar.2 w) (hnear.2 w)

/-- PAPER: Main Axler Zheng.tex:343-352,400-419
Use the two cutoffs in order and pull compactness back through the embedding. -/
theorem compactFromSlices {Q : ℂ → ℝ} {ρ : D → ℝ} {S : H Q →L[ℂ] H Q}
    (hscale : ScaleFor Q ρ) (hlocal : localPairDecay Q ρ S)
    {C : ℝ} (hC : 0 < C) (hdiag : ∀ z : D, Real.exp (-Q z.val) * ‖K Q z‖ ≤ C / ρ z)
    (htail : schurTailSmall ρ (weightedOpKernel Q S))
    (U : H Q →L[ℂ] DiskL2) (V : DiskL2 →L[ℂ] H Q) (A : DiskL2 →L[ℂ] DiskL2)
    (hS : S = V.comp (A.comp U)) (hA : representsKernel A (weightedOpKernel Q S))
    (hcut : ∀ R r : ℝ, 0 < R → 0 < r → r < 1 → ∃ B : DiskL2 →L[ℂ] DiskL2,
      IsCompactOperator B ∧ representsKernel B (interiorSlice ρ (weightedOpKernel Q S) R r)) :
    IsCompactOperator S := by
  have hcompact : IsCompactOperator A := by
    have hc : IsClosed {B : DiskL2 →L[ℂ] DiskL2 | IsCompactOperator B} :=
      isClosed_setOfPred_isCompactOperator
    apply hc.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    have he : 0 < ε / 3 := by positivity
    obtain ⟨R, hR, hfar⟩ := htail _ he
    obtain ⟨r, hr, hr1, hnear⟩ := nearBoundaryEstimate hscale hlocal hC hdiag hR he
    obtain ⟨B, hB, hrep⟩ := hcut R r hR hr hr1
    refine ⟨B, hB, ?_⟩
    rw [dist_eq_norm]
    exact (kernelDifference hA hrep (add_nonneg he.le he.le)
      (schurSplit hscale.2.1 hA.1 he.le he.le hfar hnear)).trans_lt (by linarith)
  rw [hS]
  exact (hcompact.comp_clm U).clm_comp V

/-- PAPER: Main Axler Zheng.tex:405-409
An interior kernel is bounded since the scale is positive on the closed subdisk. -/
theorem interiorSliceBound {Q : ℂ → ℝ} {ρ : D → ℝ} (hscale : ScaleFor Q ρ)
    {C : ℝ} (hdiag : ∀ z : D, Real.exp (-Q z.val) * ‖K Q z‖ ≤ C / ρ z)
    (S : H Q →L[ℂ] H Q) (R r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ M : ℝ, ∀ z w, ‖interiorSlice ρ (weightedOpKernel Q S) R r z w‖ ≤ M := by
  let E := {z : D | ‖z.val‖ ≤ r}
  have hc : IsCompact E := by
    rw [Subtype.isCompact_iff]
    have he : (Subtype.val : D → ℂ) '' E = Metric.closedBall 0 r := by
      ext x
      rw [Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        exact ⟨⟨x, Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hx.trans_lt hr1)⟩, hx, rfl⟩
    rw [he]
    exact isCompact_closedBall _ _
  have hn : E.Nonempty := by
    refine ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
    change ‖(0 : ℂ)‖ ≤ r
    simpa using hr.le
  obtain ⟨a, _, ha⟩ := hc.exists_isMinOn hn (scaleContinuous hscale.2.1).continuousOn
  have hk (z : D) : ‖k Q z‖ ≤ 1 := by
    by_cases hz : K Q z = 0
    · simp [k, hz]
    rw [k, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  refine ⟨C ^ 2 * ‖S‖ / (ρ a * ρ a), ?_⟩
  intro z w
  unfold interiorSlice
  split
  · rename_i h
    have hpair : ‖inner ℂ (k Q z) (S (k Q w))‖ ≤ ‖S‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      calc
        _ ≤ 1 * (‖S‖ * 1) := mul_le_mul (hk z)
          ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hk w) (norm_nonneg _)))
          (norm_nonneg _) zero_le_one
        _ = ‖S‖ := by simp
    refine (weightedOpKernelBound hdiag S z w hpair).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (hscale.1 a) (hscale.1 a))
      (mul_le_mul (ha h.2.1) (ha h.2.2) (hscale.1 a).le (hscale.1 z).le)
  · rw [norm_zero]
    have := hscale.1 a
    positivity

/-- PAPER: Main Axler Zheng.tex:333-421
Apply the two cutoffs at a single scale to a represented operator.
Only local pair decay and small Schur tails are needed from Lemmas A and B. -/
theorem compactOfRepresentedKernel {Q : ℂ → ℝ} {ρ : D → ℝ} (hρ : ScaleFor Q ρ)
    {S : H Q →L[ℂ] H Q} (hlocal : localPairDecay Q ρ S)
    (htail : schurTailSmall ρ (weightedOpKernel Q S))
    {C : ℝ} (hC : 0 < C) (hdiag : ∀ z : D, Real.exp (-Q z.val) * ‖K Q z‖ ≤ C / ρ z)
    (liftS : ∃ (U : H Q →L[ℂ] DiskL2) (V : DiskL2 →L[ℂ] H Q)
      (A : DiskL2 →L[ℂ] DiskL2), S = V.comp (A.comp U) ∧ representsKernel A (weightedOpKernel Q S))
    (hs : ∀ F : D → D → ℂ, Measurable (Function.uncurry F) → (∃ M : ℝ, ∀ z w, ‖F z w‖ ≤ M) →
      ∃ B : DiskL2 →L[ℂ] DiskL2, IsCompactOperator B ∧ representsKernel B F) :
    IsCompactOperator S := by
  obtain ⟨U, V, A, heq, hrep⟩ := liftS
  refine compactFromSlices hρ hlocal hC hdiag htail U V A heq hrep ?_
  intro R r _ hr hr1
  refine hs _ ?_ (interiorSliceBound hρ hdiag S R r hr hr1)
  have hcont := scaleContinuous hρ.2.1
  apply Measurable.ite _ hrep.1 measurable_const
  change MeasurableSet {p : D × D | ‖p.1.val - p.2.val‖ ≤ R * min (ρ p.1) (ρ p.2) ∧
    ‖p.1.val‖ ≤ r ∧ ‖p.2.val‖ ≤ r}
  exact (measurableSet_le (by fun_prop : Measurable (fun p : D × D => ‖p.1.val - p.2.val‖))
    (by fun_prop : Measurable (fun p : D × D => R * min (ρ p.1) (ρ p.2)))).inter
    ((measurableSet_le (by fun_prop : Measurable (fun p : D × D => ‖p.1.val‖))
      (show Measurable (fun _ : D × D => r) from measurable_const)).inter
      (measurableSet_le (by fun_prop : Measurable (fun p : D × D => ‖p.2.val‖))
        (show Measurable (fun _ : D × D => r) from measurable_const)))

/-- INTERNAL: Assemble the sufficiency direction with the outstanding analytic
inputs separated from the two-cutoff argument.
TEXLINE: Main Axler Zheng.tex:424 -/
theorem boundaryZeroCompactOfEstimates (Q : ℂ → ℝ) (hQ : W₀ Q)
    (S : H Q →L[ℂ] H Q) (hS : T_alg Q S)
    (inputs :
      (∀ ρ, ScaleFor Q ρ → ∃ C : ℝ, 0 < C ∧
        ∀ z : D, Real.exp (-Q z.val) * ‖K Q z‖ ≤ C / ρ z)
    ∧ (∀ ρ, ScaleFor Q ρ → BoundaryZero (Berezin Q S) → localPairDecay Q ρ S)
    ∧ (∀ ρ, ScaleFor Q ρ → T_alg Q S → schurTailSmall ρ (weightedOpKernel Q S))
    ∧ (∃ (U : H Q →L[ℂ] DiskL2) (V : DiskL2 →L[ℂ] H Q)
      (A : DiskL2 →L[ℂ] DiskL2), S = V.comp (A.comp U) ∧ representsKernel A (weightedOpKernel Q S))
    ∧ (∀ F : D → D → ℂ, Measurable (Function.uncurry F) → (∃ M : ℝ, ∀ z w, ‖F z w‖ ≤ M) →
      ∃ B : DiskL2 →L[ℂ] DiskL2, IsCompactOperator B ∧ representsKernel B F)) :
    BoundaryZero (Berezin Q S) → IsCompactOperator S := by
  intro hz
  obtain ⟨diag, lemmaA, lemmaB, liftS, hs⟩ := inputs
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ScaleFor Q ρ := hQ.2.2
  obtain ⟨C, hC, hdiag⟩ := diag ρ hρ
  exact compactOfRepresentedKernel hρ (lemmaA ρ hρ hz) (lemmaB ρ hρ hS) hC hdiag liftS hs

open scoped ComplexConjugate
open ContinuousLinearMap

/-- PAPER: Main Axler Zheng.tex:347-352
Each kernel row is the conjugate of an embedded adjoint vector. -/
theorem weightedKernelRow {Q : ℂ → ℝ} [CompleteSpace (H Q)]
    (S : H Q →L[ℂ] H Q) (z w : D) :
    weightedOpKernel Q S z w =
      conj (weightedDiskPoint Q (adjoint S (Real.exp (-Q z.val) • K Q z)) w) := by
  rw [weightedDiskPoint, RCLike.conj_smul, inner_conj_symm, adjoint_inner_left,
    inner_smul_left_eq_smul (𝕜 := ℂ) (K Q z) _ (Real.exp (-Q z.val)), ← mul_smul,
    mul_comm, weightedOpKernel]

/-- INTERNAL: Separate continuity suffices for joint measurability of the kernel.
TEXLINE: Main Axler Zheng.tex:343-352 -/
theorem weightedKernelMeasurable {Q : ℂ → ℝ} [CompleteSpace (H Q)]
    (hQ : W₀ Q) (hk : kernelReproducesOnDisk Q) (S : H Q →L[ℂ] H Q) :
    Measurable (Function.uncurry (weightedOpKernel Q S)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro w
    have h := (weightedDiskRep hQ hk (S (K Q w))).1
    have hc : Continuous (fun _ : D => Real.exp (-Q w.val)) := continuous_const
    convert hc.smul h using 1
    funext z
    change weightedOpKernel Q S z w = Real.exp (-Q w.val) • weightedDiskPoint Q (S (K Q w)) z
    rw [weightedDiskPoint, ← mul_smul, mul_comm, weightedOpKernel]
  · intro z
    rw [show weightedOpKernel Q S z = _ from funext (weightedKernelRow S z)]
    exact (Complex.continuous_conj.comp (weightedDiskRep hQ hk _).1).measurable

/-- PAPER: Main Axler Zheng.tex:343-352
Realize S as the compression of its unweighted integral operator. -/
theorem weightedKernelFactorization {Q : ℂ → ℝ} [CompleteSpace (H Q)]
    (hQ : W₀ Q) (hk : kernelReproducesOnDisk Q) (S : H Q →L[ℂ] H Q) :
    ∃ (U : H Q →L[ℂ] DiskL2) (V : DiskL2 →L[ℂ] H Q) (A : DiskL2 →L[ℂ] DiskL2),
      S = V.comp (A.comp U) ∧ representsKernel A (weightedOpKernel Q S) := by
  obtain ⟨i, hi⟩ := weightedDiskIsometry hQ hk
  let U : H Q →L[ℂ] DiskL2 := i.toContinuousLinearMap
  let V := adjoint U
  let A := U.comp (S.comp V)
  have hv (f : H Q) : V (U f) = f := by
    apply ext_inner_right ℂ
    intro g
    exact (adjoint_inner_left U g (U f)).trans (i.inner_map_map f g)
  refine ⟨U, V, A, ?_, weightedKernelMeasurable hQ hk S, ?_⟩
  · apply ContinuousLinearMap.ext
    intro f
    change S f = V (U (S (V (U f))))
    rw [hv, hv]
  · intro f
    have hout : ⇑(A f) =ᵐ[dA.comap (Subtype.val : D → ℂ)] weightedDiskPoint Q (S (V f)) :=
      hi _
    filter_upwards [hout] with z hz
    let v := Real.exp (-Q z.val) • K Q z
    have he : (fun w => inner ℂ (U (adjoint S v) w) (f w)) =ᵐ[dA.comap (Subtype.val : D → ℂ)]
        fun w => weightedOpKernel Q S z w * f w := by
      filter_upwards [hi (adjoint S v)] with w hw
      rw [RCLike.inner_apply', weightedKernelRow S z w]
      exact congrArg (fun c => conj c * f w) hw
    refine ⟨(L2.integrable_inner (𝕜 := ℂ) (U (adjoint S v)) f).congr he, ?_⟩
    rw [← integral_congr_ae he, ← L2.inner_def, ← adjoint_inner_right, adjoint_inner_left]
    exact hz.trans (inner_smul_left_eq_smul (𝕜 := ℂ) (K Q z) (S (V f))
      (Real.exp (-Q z.val))).symm

/-- INTERNAL: Reduce sufficiency to the Bergman space and kernel estimates.
TEXLINE: Main Axler Zheng.tex:424 -/
theorem boundaryZeroCompactOfBergmanBounds (Q : ℂ → ℝ) (hQ : W₀ Q)
    (S : H Q →L[ℂ] H Q) (hS : T_alg Q S)
    (hcomplete : CompleteSpace (H Q)) (hk : kernelReproducesOnDisk Q)
    (hdiag : ∀ ρ, ScaleFor Q ρ → ∃ C : ℝ, 0 < C ∧
      ∀ z : D, Real.exp (-Q z.val) * ‖K Q z‖ ≤ C / ρ z)
    (hlocal : ∀ ρ, ScaleFor Q ρ → BoundaryZero (Berezin Q S) → localPairDecay Q ρ S)
    (htail : ∀ ρ, ScaleFor Q ρ → T_alg Q S → schurTailSmall ρ (weightedOpKernel Q S)) :
    BoundaryZero (Berezin Q S) → IsCompactOperator S := by
  exact boundaryZeroCompactOfEstimates Q hQ S hS
    ⟨hdiag, hlocal, htail, weightedKernelFactorization hQ hk S, boundedKernelDiskCompact⟩

/-- INTERNAL: The upper estimate on holomorphic representatives supplies
completeness, reproduction and the diagonal bound used in Lemma C.
TEXLINE: Main Axler Zheng.tex:32,81-86,424 -/
theorem boundaryZeroCompactOfPointwiseBounds (Q : ℂ → ℝ) (hQ : W₀ Q)
    (S : H Q →L[ℂ] H Q) (hS : T_alg Q S)
    (hp : ∀ ρ, ScaleFor Q ρ → ∃ C : ℝ, 0 < C ∧
      bergmanEvalControl Q (fun z => C / ρ z / Real.exp (-Q z.val)))
    (hlocal : ∀ ρ, ScaleFor Q ρ → BoundaryZero (Berezin Q S) → localPairDecay Q ρ S)
    (htail : ∀ ρ, ScaleFor Q ρ → T_alg Q S → schurTailSmall ρ (weightedOpKernel Q S)) :
    BoundaryZero (Berezin Q S) → IsCompactOperator S := by
  have hc (ρ : D → ℝ) (hρ : ScaleFor Q ρ) (C : ℝ) :
      Continuous (fun z : D => C / ρ z / Real.exp (-Q z.val)) :=
    (continuous_const.div (scaleContinuous hρ.2.1) (fun z => (hρ.1 z).ne')).div
      (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg)
      (fun z => (Real.exp_pos _).ne')
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ScaleFor Q ρ := hQ.2.2
  obtain ⟨C, _, hb⟩ := hp ρ hρ
  refine boundaryZeroCompactOfBergmanBounds Q hQ S hS
    (bergmanCompleteOfLocalBound hb (hc ρ hρ C)) (bergmanKernelSpec hb (hc ρ hρ C))
    ?_ hlocal htail
  intro σ hσ
  obtain ⟨M, hM, hm⟩ := hp σ hσ
  refine ⟨M, hM, fun z => ?_⟩
  rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _)]
  have := hσ.1 z
  exact bergmanKernelNormBound hm (hc σ hσ M) z (by positivity)

end AxlerZhengPaper.Analysis
