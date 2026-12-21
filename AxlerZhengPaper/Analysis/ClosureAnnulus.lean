import AxlerZhengPaper.Analysis.ClosureCarrier
import AxlerZhengPaper.Analysis.CompactWeakLimit

/-! # Reduction to an annulus
We construct the restriction of U to the annulus directly as U minus its
compact interior restriction. This also gives its adjoint without needing
a separate multiplication operator on the whole disk.
-/

noncomputable section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ComplexConjugate ENNReal

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:477-487. Compactness passes to the adjoint.
Apply compactness of AA* to weak differences in the target unit ball. -/
theorem compactAdjointOfSeparable {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
    {A : E →L[ℂ] F} (hA : IsCompactOperator A) : IsCompactOperator (adjoint A) := by
  let B := adjoint A
  apply (isCompactOperator_iff_image_closedBall_subset_compact B.toLinearMap zero_lt_one).mpr
  refine ⟨B '' Metric.closedBall 0 1, IsSeqCompact.isCompact ?_, Set.Subset.rfl⟩
  intro y hy
  choose f hf hfy using hy
  simp only [Metric.mem_closedBall, dist_zero_right] at hf
  obtain ⟨g, hg, φ, hφ, hw⟩ := weakBallSubsequence f hf
  refine ⟨B g, ⟨g, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩, φ, hφ, ?_⟩
  rw [show y = fun n => B (f n) from (funext hfy).symm]
  let u := fun n => f (φ n) - g
  have hb (n) : ‖u n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf (φ n)])
  have hlim : Tendsto (fun n => A (B (u n))) atTop (𝓝 0) := by
    apply tendsto_zero_of_isCompactOperator_of_weakly_null (S := A.comp B) (hA.comp_clm B)
      (Eventually.of_forall hb)
    intro l
    obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℂ F).surjective l
    simpa only [u, map_sub, InnerProductSpace.toDual_apply_apply, sub_self] using
      (hw v).sub (tendsto_const_nhds (x := inner ℂ v g))
  have ht : Tendsto (fun n => ‖B (u n)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => 2 * ‖A (B (u n))‖) atTop (𝓝 0) by
        simpa using hlim.norm.const_mul 2)
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    refine (RCLike.re_le_norm _).trans ?_
    change ‖inner ℂ (adjoint A (u n)) (B (u n))‖ ≤ _
    rw [adjoint_inner_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, u, map_sub, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

variable {Q : ℂ → ℝ} {ρ : D → ℝ}

/-- PAPER: Main Axler Zheng.tex:477-487. The interior evaluation vectors
are uniformly bounded, so the compact kernel pairing lemma applies. -/
theorem annulusRestriction [CompleteSpace (H Q)] (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    (i : H Q →ₗᵢ[ℂ] DiskL2) (hi : ∀ f, ⇑(i f) =ᵐ[diskMeasure] weightedDiskPoint Q f)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ V : H Q →L[ℂ] DiskL2, ‖V‖ ≤ 1 ∧ IsCompactOperator (i.toContinuousLinearMap - V) ∧
      ∀ f, ⇑(V f) =ᵐ[diskMeasure] fun z =>
        if r < ‖z.val‖ then weightedDiskPoint Q f z else 0 := by
  haveI := diskMeasureFinite
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  haveI : TopologicalSpace.SeparableSpace (H Q) := i.isometry.isEmbedding.separableSpace
  obtain ⟨C, hC, hdiag⟩ := diagonalUpperEstimate hQ hρ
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
  have hn : E.Nonempty := ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩, by
    change ‖(0 : ℂ)‖ ≤ r
    simpa using hr.le⟩
  obtain ⟨a, _, ha⟩ := hc.exists_isMinOn hn (scaleContinuous hρ.2.1).continuousOn
  let u := E.indicator (fun z : D => Real.exp (-Q z.val) • K Q z)
  have hu (z) : ‖u z‖ ≤ C / ρ a := by
    by_cases hz : z ∈ E
    · rw [show u z = _ from Set.indicator_of_mem hz _, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (hdiag z).trans (div_le_div_of_nonneg_left hC.le (hρ.1 a) (ha hz))
    · rw [show u z = 0 from Set.indicator_of_notMem hz _, norm_zero]
      exact div_nonneg hC.le (hρ.1 a).le
  have he (f : H Q) : (fun z => inner ℂ (u z) f) = E.indicator (weightedDiskPoint Q f) := by
    funext z
    by_cases hz : z ∈ E <;> simp [u, hz, weightedDiskPoint, inner_smul_left_eq_smul]
  have hm (f : H Q) : AEStronglyMeasurable (fun z => inner ℂ (u z) f) diskMeasure := by
    rw [he]
    exact ((weightedDiskRep hQ (bergmanComplete hQ).2 f).1.measurable.indicator
      hc.measurableSet).aestronglyMeasurable
  obtain ⟨P, hp, hP⟩ := kernelPairingOperator u hu hm
  let V := i.toContinuousLinearMap - P
  have hv (f) : ⇑(V f) =ᵐ[diskMeasure] fun z =>
      if r < ‖z.val‖ then weightedDiskPoint Q f z else 0 := by
    filter_upwards [Lp.coeFn_sub (i f) (P f), hi f, (hP f).trans (EventuallyEq.of_eq (he f))]
      with z hz hi' hp'
    change (i f - P f) z = _
    rw [hz, Pi.sub_apply, hi', hp']
    by_cases h : r < ‖z.val‖
    · simp [h, E, not_le.mpr h]
    · simp [h, E, le_of_not_gt h]
  refine ⟨V, opNorm_le_bound V zero_le_one ?_, by simpa [V] using hp, hv⟩
  intro f
  rw [one_mul, ← i.norm_map f]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hv f, hi f] with z hz hi'
  rw [hz, hi']
  split <;> simp

/-- PAPER: Main Axler Zheng.tex:477-490. Compression by a contraction. -/
def diskLift (V : H Q →L[ℂ] DiskL2) [CompleteSpace (H Q)] (S : H Q →L[ℂ] H Q) :=
  V.comp (S.comp (adjoint V))

/-- PAPER: Main Axler Zheng.tex:550-556. Annular compression is contractive. -/
theorem diskLift_bound [CompleteSpace (H Q)] {V : H Q →L[ℂ] DiskL2} (hv : ‖V‖ ≤ 1)
    (S : H Q →L[ℂ] H Q) : ‖diskLift V S‖ ≤ ‖S‖ := by
  refine (opNorm_comp_le _ _).trans ?_
  have h := (opNorm_comp_le S (adjoint V)).trans
    (mul_le_mul_of_nonneg_left (show ‖adjoint V‖ ≤ 1 by simpa using hv) (norm_nonneg S))
  simpa using mul_le_mul hv h (norm_nonneg _) zero_le_one

/-- PAPER: Main Axler Zheng.tex:477-490. The two compact summands. -/
theorem compact_diskLift_sub [CompleteSpace (H Q)] {U V : H Q →L[ℂ] DiskL2}
    (h : IsCompactOperator (U - V)) (S : H Q →L[ℂ] H Q) :
    IsCompactOperator (diskLift U S - diskLift V S) := by
  haveI := diskMeasureFinite
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have he : diskLift U S - diskLift V S =
      (U - V).comp (S.comp (adjoint U)) + (V.comp S).comp (adjoint (U - V)) := by
    ext1 f
    simp [diskLift, map_sub]
  rw [he]
  exact (h.comp_clm _).add ((compactAdjointOfSeparable h).clm_comp (V.comp S))

/-- PAPER: Main Axler Zheng.tex:477-490,517. The kernel of the doubly restricted lift. -/
def annulusKernel (r : ℝ) (F : D → D → ℂ) (z w : D) : ℂ :=
  if r < ‖z.val‖ ∧ r < ‖w.val‖ then F z w else 0

/-- PAPER: Main Axler Zheng.tex:477-490,517. The row calculation of Lemma C
with the restricted embedding in both slots. -/
theorem annulusKernel_rep [CompleteSpace (H Q)] (hQ : W₀ Q) {r : ℝ}
    {V : H Q →L[ℂ] DiskL2} (hv : ∀ f, ⇑(V f) =ᵐ[diskMeasure] fun z =>
      if r < ‖z.val‖ then weightedDiskPoint Q f z else 0) (S : H Q →L[ℂ] H Q) :
    representsKernel (diskLift V S) (annulusKernel r (weightedOpKernel Q S)) := by
  refine ⟨Measurable.ite
    ((measurableSet_lt measurable_const (measurable_fst.subtype_val.norm)).inter
      (measurableSet_lt measurable_const (measurable_snd.subtype_val.norm)))
    (weightedKernelMeasurable hQ (bergmanComplete hQ).2 S) measurable_const, ?_⟩
  intro f
  filter_upwards [hv (S (adjoint V f))] with z hz
  by_cases h : r < ‖z.val‖
  · let v := Real.exp (-Q z.val) • K Q z
    have he : (fun w => inner ℂ (V (adjoint S v) w) (f w)) =ᵐ[diskMeasure]
        fun w => annulusKernel r (weightedOpKernel Q S) z w * f w := by
      filter_upwards [hv (adjoint S v)] with w hw
      rw [RCLike.inner_apply', hw, annulusKernel, weightedKernelRow S z w]
      by_cases hw' : r < ‖w.val‖ <;> simp [h, hw', v]
    refine ⟨(L2.integrable_inner (𝕜 := ℂ) (V (adjoint S v)) f).congr he, ?_⟩
    rw [← integral_congr_ae he, ← L2.inner_def, ← adjoint_inner_right, adjoint_inner_left]
    rw [ite_eq_left h] at hz
    exact hz.trans (inner_smul_left_eq_smul (𝕜 := ℂ) (K Q z) (S (adjoint V f))
      (Real.exp (-Q z.val))).symm
  · simp [annulusKernel, h, diskLift, hz]

/-- PAPER: Main Axler Zheng.tex:477-490. The epsilon formulation of (annulus). -/
theorem compactOfAnnulus [CompleteSpace (H Q)] (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    (S : H Q →L[ℂ] H Q)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ V : H Q →L[ℂ] DiskL2, ‖V‖ ≤ 1 → (∀ f, ⇑(V f) =ᵐ[diskMeasure] fun z =>
        if r < ‖z.val‖ then weightedDiskPoint Q f z else 0) → ‖diskLift V S‖ < ε) :
    IsCompactOperator S := by
  obtain ⟨i, hi⟩ := weightedDiskIsometry hQ (bergmanComplete hQ).2
  let U := i.toContinuousLinearMap
  have hc : IsCompactOperator (diskLift U S) := by
    apply (show IsClosed {B : DiskL2 →L[ℂ] DiskL2 | IsCompactOperator B} from
      isClosed_setOfPred_isCompactOperator).closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr, hr1, hs⟩ := hsmall ε hε
    obtain ⟨V, hv, hp, he⟩ := annulusRestriction hQ hρ i hi hr hr1
    refine ⟨_, compact_diskLift_sub hp S, ?_⟩
    rw [dist_eq_norm, sub_sub_cancel]
    exact hs V hv he
  have hu (f : H Q) : adjoint U (U f) = f := by
    apply ext_inner_right ℂ
    intro g
    exact (adjoint_inner_left U g (U f)).trans (i.inner_map_map f g)
  have he : S = (adjoint U).comp ((diskLift U S).comp U) := by
    ext1 f
    simp only [diskLift, comp_apply, hu]
  rw [he]
  exact (hc.comp_clm U).clm_comp (adjoint U)

#print axioms compactAdjointOfSeparable
#print axioms annulusRestriction
#print axioms diskLift_bound
#print axioms compact_diskLift_sub
#print axioms annulusKernel_rep
#print axioms compactOfAnnulus

end AxlerZhengPaper.Analysis
