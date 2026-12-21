import AxlerZhengPaper.Analysis.ConditionalSufficiency
import AxlerZhengPaper.Analysis.DecayEstimateProof
import AxlerZhengPaper.Analysis.DiagonalLowerProof

/-! # Sufficiency in Theorem 1, unconditionally

The kernel estimates (6) and (7) are proved in `DiagonalLowerProof` and
`DecayEstimateProof`, and (8) follows from (7). Plugging them into
`berezinToCompactOfDiagonalDecay` leaves no hypothesis beyond `W₀`.
-/

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:38-46,422-424
Sufficiency in Theorem 1 for any admissible scale `ρ`, with (6), (7), (8) proved. -/
theorem berezinToCompactOfScale {Q : ℂ → ℝ} (hQ : W₀ Q) {ρ : D → ℝ} (hρ : ScaleFor Q ρ)
    {S : H Q →L[ℂ] H Q} (hS : T_alg Q S) :
    BoundaryZero (Berezin Q S) → IsCompactOperator S :=
  berezinToCompactOfDiagonalDecay hQ hρ hS (diagonalEstimateProof hQ hρ)
    (decayEstimateProof hQ hρ)

/-- PAPER: Main Axler Zheng.tex:38-46,422-424
Sufficiency in Theorem 1: the scale `ρ` is the one supplied by `W₀`. -/
theorem berezinToCompactOfW₀ {Q : ℂ → ℝ} (hQ : W₀ Q) {S : H Q →L[ℂ] H Q}
    (hS : T_alg Q S) : BoundaryZero (Berezin Q S) → IsCompactOperator S := by
  obtain ⟨-, -, ρ, hρ⟩ := id hQ
  exact berezinToCompactOfScale hQ hρ hS

end AxlerZhengPaper.Analysis

#print axioms AxlerZhengPaper.Analysis.berezinToCompactOfW₀
