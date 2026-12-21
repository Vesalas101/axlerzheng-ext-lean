import AxlerZhengPaper.Model.Prelude
import AxlerZhengPaper.Model.Prior
import AxlerZhengPaper.Meta.ModelClosure
import AxlerZhengPaper.Analysis.BergmanKernelWeakLimit
import AxlerZhengPaper.Analysis.BergmanPointwiseBound
import AxlerZhengPaper.Analysis.CompactWeakLimit

open Filter Topology MeasureTheory

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:426-434
Necessity for every compact operator on the weighted Bergman space. -/
theorem boundaryZero_berezin_of_isCompactOperator {Q : ℂ → ℝ} (hQ : W₀ Q)
    {S : H Q →L[ℂ] H Q} (hS : IsCompactOperator S) : BoundaryZero (Berezin Q S) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ScaleFor Q ρ := hQ.2.2
  obtain ⟨C, _, hb⟩ := bergmanPointwiseBound hQ ρ hρ
  have hc : Continuous (fun z : D => C / ρ z / Real.exp (-Q z.val)) :=
    (continuous_const.div (scaleContinuous hρ.2.1) (fun z => (hρ.1 z).ne')).div
      (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg)
      (fun z => (Real.exp_pos _).ne')
  let _ : CompleteSpace (H Q) := bergmanCompleteOfLocalBound hb hc
  have hd : ∀ᵐ w ∂dA, w ∈ D :=
    Measure.ae_smul_measure (ae_restrict_mem Metric.isOpen_ball.measurableSet) _
  have hμ : ∀ᵐ w ∂WeightedArea Q, ‖w‖ < 1 := by
    have hw : ∀ᵐ w ∂WeightedArea Q, w ∈ D := (withDensity_absolutelyContinuous _ _).ae_le hd
    simpa [D, Metric.mem_ball] using hw
  let l := comap (fun z : D => ‖z.val‖) (𝓝[<] (1 : ℝ))
  have hz : Tendsto (fun z : D => ‖z.val‖) l (𝓝 1) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hw : ∀ φ : H Q →L[ℂ] ℂ, Tendsto (fun z => φ (k Q z)) l (𝓝 0) :=
    tendsto_normalized_bergman_kernel_weakly hμ (H Q) (fun _ => Iff.rfl)
      (K Q) (bergmanKernelSpec hb hc) id hz
  have hk (z : D) : ‖k Q z‖ ≤ 1 := norm_normalize_le_one (K Q z)
  have ht := tendsto_zero_of_isCompactOperator_of_weakly_null hS
    (u := k Q) (Eventually.of_forall hk) hw
  intro ε hε
  have hev : ∀ᶠ z in l, ‖S (k Q z)‖ < ε :=
    (tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually (gt_mem_nhds hε)
  obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.mp hev
  obtain ⟨r, hr, hrs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  refine ⟨max r (1/2), lt_max_of_lt_right (by norm_num),
    max_lt (show r < 1 from hr) (by norm_num), fun z hz' => ?_⟩
  have hz1 : ‖z.val‖ < 1 := by simpa [D, Metric.mem_ball] using z.property
  have hsmall : ‖S (k Q z)‖ < ε :=
    @hsub z (hrs ⟨lt_of_le_of_lt (le_max_left _ _) hz', hz1⟩)
  exact lt_of_le_of_lt ((norm_inner_le_norm (k Q z) (S (k Q z))).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hk z))) hsmall

/-- PAPER: Main Axler Zheng.tex:426-434
The necessity direction of Theorem 1, specialized to the charter statement. -/
theorem compactToBerezinProof (hprior : Prior) (Q : ℂ → ℝ) (hQ : W₀ Q)
    (S : H Q →L[ℂ] H Q) (hS : T_alg Q S) : IsCompactOperator S → BoundaryZero (Berezin Q S) := by
  -- Neither the prior nor algebra membership is needed for necessity.
  clear hprior hS
  exact boundaryZero_berezin_of_isCompactOperator hQ

end AxlerZhengPaper.Analysis
