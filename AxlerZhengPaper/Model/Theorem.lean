import AxlerZhengPaper.Model.Prelude
import AxlerZhengPaper.Model.Prior
import AxlerZhengPaper.Meta.ModelClosure
import AxlerZhengPaper.Analysis.CompactToBerezinProof
import AxlerZhengPaper.Analysis.MainSufficiency

/-!
# The Axler–Zheng compactness criterion

The two implications in Main Axler Zheng.tex, lines 38–43, use the same
algebraic domain. The proof pass must separately verify the HLS diagonal
estimate (Theorem 3.2), decay (Theorem 3.3) and absolute row bound
(Corollary 3.2) with normalized area before using them in the argument.
-/

namespace AxlerZhengPaper

theorem compact_implies_boundaryZero (hprior : Prior) (Q : ℂ → ℝ) (hQ : W₀ Q)
    (S : H Q →L[ℂ] H Q) (hS : T_alg Q S) :
    IsCompactOperator S → BoundaryZero (Berezin Q S) :=
  Analysis.compactToBerezinProof hprior Q hQ S hS

theorem boundaryZero_implies_compact (hprior : Prior) (Q : ℂ → ℝ) (hQ : W₀ Q)
    (S : H Q →L[ℂ] H Q) (hS : T_alg Q S) :
    BoundaryZero (Berezin Q S) → IsCompactOperator S :=
  -- The scale ρ is the one supplied by `W₀`; (6), (7), (8) are proved in `Analysis/`.
  Analysis.berezinToCompactOfW₀ hQ hS

/-- The main theorem for finite sums of ordered Toeplitz products. -/
theorem thm_main (hprior : Prior) (Q : ℂ → ℝ) (hQ : W₀ Q)
    (S : H Q →L[ℂ] H Q) (hS : T_alg Q S) :
    IsCompactOperator S ↔ BoundaryZero (Berezin Q S) :=
  ⟨compact_implies_boundaryZero hprior Q hQ S hS,
   boundaryZero_implies_compact hprior Q hQ S hS⟩

end AxlerZhengPaper

#modelClosureOfType AxlerZhengPaper.thm_main
#print axioms AxlerZhengPaper.thm_main

#surplusIn AxlerZhengPaper.Model from AxlerZhengPaper.thm_main
