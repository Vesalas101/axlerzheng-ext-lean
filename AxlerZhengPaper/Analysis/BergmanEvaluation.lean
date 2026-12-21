import AxlerZhengPaper.Model.Prelude
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# From pointwise bounds to Bergman evaluation

A continuous majorant for the norms of evaluations gives locally uniform
convergence of norm-Cauchy sequences of holomorphic representatives.
-/

noncomputable section
open MeasureTheory Topology Filter

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: Formulate a pointwise estimate before evaluation is known to exist.
TEXLINE: Main Axler Zheng.tex:32,81-86 -/
def bergmanEvalControl (Q : ℂ → ℝ) (B : D → ℝ) : Prop :=
  ∀ (f : H Q) (g : ℂ → ℂ), DifferentiableOn ℂ g D → ⇑f.val =ᵐ[WeightedArea Q] g →
    ∀ z : D, ‖g z.val‖ ≤ B z * ‖f‖

variable {Q : ℂ → ℝ} {B : D → ℝ}

/-- INTERNAL: The bound on the zero class determines every representative pointwise.
TEXLINE: Main Axler Zheng.tex:32 -/
theorem bergmanEvaluationUnique (hb : bergmanEvalControl Q B)
    (f : H Q) {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) (hh : DifferentiableOn ℂ h D)
    (eg : ⇑f.val =ᵐ[WeightedArea Q] g) (eh : ⇑f.val =ᵐ[WeightedArea Q] h) (z : D) :
    g z.val = h z.val := by
  have he : ⇑(f - f).val =ᵐ[WeightedArea Q] g - h :=
    (Lp.coeFn_sub f.val f.val).trans (eg.sub eh)
  have h0 := hb _ _ (hg.sub hh) he z
  simp only [Pi.sub_apply, sub_self, norm_zero, mul_zero] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

/-- PAPER: Main Axler Zheng.tex:32
A bound on representatives makes the selected evaluation continuous and correct. -/
theorem bergmanEvaluationSpec (hb : bergmanEvalControl Q B) (z : D) :
    ∀ (f : H Q) (g : ℂ → ℂ), DifferentiableOn ℂ g D → ⇑f.val =ᵐ[WeightedArea Q] g →
      Evaluation Q z f = g z.val := by
  have hrep : ∀ f : H Q, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      ⇑f.val =ᵐ[WeightedArea Q] g := fun f => f.property
  choose g hg he using hrep
  let E : H Q →ₗ[ℂ] ℂ :=
    { toFun := fun f => g f z.val
      map_add' := by
        intro f h
        exact bergmanEvaluationUnique hb (f + h) (hg _) ((hg f).add (hg h)) (he _)
          ((Lp.coeFn_add f.val h.val).trans ((he f).add (he h))) z
      map_smul' := by
        intro c f
        exact bergmanEvaluationUnique hb (c • f) (hg _) ((hg f).const_smul c) (he _)
          ((Lp.coeFn_smul c f.val).trans ((he f).mono fun _ e => congrArg (c • ·) e)) z }
  unfold Evaluation
  refine Classical.epsilon_spec (p := fun L : H Q →L[ℂ] ℂ =>
    ∀ (f : H Q) (h : ℂ → ℂ), DifferentiableOn ℂ h D → ⇑f.val =ᵐ[WeightedArea Q] h →
      L f = h z.val) ?_
  refine ⟨E.mkContinuous (B z) (fun f => hb f _ (hg f) (he f) z), ?_⟩
  intro f h hh eh
  exact bergmanEvaluationUnique hb f (hg f) hh (he f) eh z

/-- PAPER: Main Axler Zheng.tex:32
The representatives of a norm-Cauchy sequence are uniformly Cauchy on compact sets. -/
theorem bergmanLocalLimit (hb : bergmanEvalControl Q B) (hc : Continuous B)
    (f : ℕ → Lp ℂ 2 (WeightedArea Q)) (hf : CauchySeq f)
    (g : ℕ → ℂ → ℂ) (hg : ∀ n, DifferentiableOn ℂ (g n) D)
    (he : ∀ n, ⇑(f n) =ᵐ[WeightedArea Q] g n) (s : Set ℂ) (hs : s ⊆ D) (hk : IsCompact s) :
    UniformCauchySeqOn g atTop s := by
  have hsub : IsCompact ((Subtype.val : D → ℂ) ⁻¹' s) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_eq_self_of_subset_left hs]
    exact hk
  obtain ⟨C, hC⟩ := hsub.bddAbove_image hc.continuousOn
  let M := max C 1
  have hM : 0 < M := lt_max_of_lt_right zero_lt_one
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / M) (div_pos hε hM)
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have he' : ⇑(f m - f n) =ᵐ[WeightedArea Q] g m - g n :=
    (Lp.coeFn_sub _ _).trans ((he m).sub (he n))
  let z : D := ⟨x, hs hx⟩
  have hz : B z ≤ M := (hC (Set.mem_image_of_mem B (show z ∈
    (Subtype.val : D → ℂ) ⁻¹' s from hx))).trans (le_max_left _ _)
  have h := hb ⟨f m - f n, ⟨_, (hg m).sub (hg n), he'⟩⟩ _ ((hg m).sub (hg n)) he' z
  rw [dist_eq_norm]
  refine h.trans_lt ?_
  change B z * ‖f m - f n‖ < ε
  rw [← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_right hz dist_nonneg).trans_lt
    ((lt_div_iff₀' hM).mp (hN m hm n hn))

/-- PAPER: Main Axler Zheng.tex:32
The weighted Bergman submodule is closed under norm limits. -/
theorem bergmanClosedOfLocalBound (hb : bergmanEvalControl Q B) (hc : Continuous B) :
    IsClosed (H Q : Set (Lp ℂ 2 (WeightedArea Q))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro f l hf ht
  have hrep : ∀ n, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      ⇑(f n) =ᵐ[WeightedArea Q] g := hf
  choose g hg he using hrep
  have hu := bergmanLocalLimit hb hc f ht.cauchySeq g hg he
  let G := fun x => limUnder atTop (fun n => g n x)
  have hp (x : ℂ) (hx : x ∈ D) : Tendsto (fun n => g n x) atTop (𝓝 (G x)) :=
    ((hu {x} (Set.singleton_subset_iff.mpr hx) isCompact_singleton).cauchySeq
      (Set.mem_singleton x)).tendsto_limUnder
  have ho : IsOpen D := Metric.isOpen_ball
  have hloc : TendstoLocallyUniformlyOn g G atTop D := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
    intro s hs hk
    exact (hu s hs hk).tendstoUniformlyOn_of_tendsto fun x hx => hp x (hs hx)
  refine ⟨G, hloc.differentiableOn (Eventually.of_forall hg) ho, ?_⟩
  obtain ⟨φ, hφ, ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hd : ∀ᵐ x ∂dA, x ∈ D := Measure.ae_smul_measure (ae_restrict_mem ho.measurableSet) _
  have hw : ∀ᵐ x ∂WeightedArea Q, x ∈ D := (withDensity_absolutelyContinuous _ _).ae_le hd
  filter_upwards [hw, ha, ae_all_iff.mpr he] with x hx hax hex
  apply tendsto_nhds_unique hax
  exact ((hp x hx).comp hφ.tendsto_atTop).congr (fun n => (hex (φ n)).symm)

/-- PAPER: Main Axler Zheng.tex:32 -/
theorem bergmanCompleteOfLocalBound (hb : bergmanEvalControl Q B) (hc : Continuous B) :
    CompleteSpace (H Q) :=
  completeSpace_coe_iff_isComplete.mpr (bergmanClosedOfLocalBound hb hc).isComplete

/-- PAPER: Main Axler Zheng.tex:32
Riesz representation implements the reproducing identity in the complete branch. -/
theorem bergmanKernelSpec (hb : bergmanEvalControl Q B) (hc : Continuous B)
    (f : H Q) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g D) (he : ⇑f.val =ᵐ[WeightedArea Q] g)
    (z : D) : inner ℂ (K Q z) f = g z.val := by
  letI := bergmanCompleteOfLocalBound hb hc
  rw [K, dif_pos (inferInstance : CompleteSpace (H Q)), InnerProductSpace.toDual_symm_apply]
  exact bergmanEvaluationSpec hb z f g hg he

/-- INTERNAL: Transfer a nonnegative pointwise majorant to kernel norms.
TEXLINE: Main Axler Zheng.tex:81-86 -/
theorem bergmanKernelNormBound (hb : bergmanEvalControl Q B) (hc : Continuous B)
    (z : D) (hz : 0 ≤ B z) : ‖K Q z‖ ≤ B z := by
  obtain ⟨g, hg, he⟩ := (K Q z).property
  have h := hb (K Q z) g hg he z
  rw [← bergmanKernelSpec hb hc _ _ hg he z, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), sq] at h
  rcases (norm_nonneg (K Q z)).eq_or_lt with h0 | hp
  · rwa [← h0]
  exact le_of_mul_le_mul_right h hp

end AxlerZhengPaper.Analysis
