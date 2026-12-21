import AxlerZhengPaper.Analysis.LemmaBAlgebra
import AxlerZhengPaper.Analysis.LemmaALocalVanishing
import AxlerZhengPaper.Analysis.LemmaCCompactness
import AxlerZhengPaper.Analysis.CompactToBerezinProof

/-! # The Corollary: the compactness criterion on `𝒜_ρ` -/

noncomputable section

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ} {ρ : D → ℝ}

/-- PAPER: Main Axler Zheng.tex:424,437-442
For every Schur-localized bounded operator, compactness is equivalent to the vanishing
of the Berezin transform at the boundary. Sufficiency is Lemma C with Lemma A; necessity
holds for every compact operator. -/
theorem compact_iff_boundaryZero_of_schurLocalized (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    {S : H Q →L[ℂ] H Q} (hS : schurLocalized ρ (weightedOpKernel Q S)) :
    IsCompactOperator S ↔ BoundaryZero (Berezin Q S) :=
  ⟨boundaryZero_berezin_of_isCompactOperator hQ,
   boundaryZeroCompactOfLocalization hQ hρ (localPairDecayOfBerezin hQ ρ hρ S) hS.2.2⟩

/-- PAPER: Main Axler Zheng.tex:437-442
**Corollary.** For `Q ∈ W₀` and `S ∈ 𝒜_ρ`, `S` is compact iff `S̃(z) → 0` as `|z| → 1⁻`. -/
theorem corollary_schurAlgebra [CompleteSpace (H Q)] (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    {S : H Q →L[ℂ] H Q} (hS : S ∈ schurAlgebra hQ hρ) :
    IsCompactOperator S ↔ BoundaryZero (Berezin Q S) :=
  compact_iff_boundaryZero_of_schurLocalized hQ hρ hS

end AxlerZhengPaper.Analysis

#print axioms AxlerZhengPaper.Analysis.schurAlgebra
#print axioms AxlerZhengPaper.Analysis.mem_schurAlgebra_iff
#print axioms AxlerZhengPaper.Analysis.tAlg_mem_schurAlgebra
#print axioms AxlerZhengPaper.Analysis.corollary_schurAlgebra
