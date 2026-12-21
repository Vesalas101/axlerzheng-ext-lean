import AxlerZhengPaper.Analysis.TheoremProof
import AxlerZhengPaper.Analysis.ToeplitzLocalization
import AxlerZhengPaper.Analysis.DecayEstimateProof

/-!
# Lemma B: Schur-norm localization of the Toeplitz algebra

For every finite sum of finite products of bounded-symbol Toeplitz operators, the
weighted operator kernel `B_S` has Schur tails outside `E_R` tending to zero as
`R → ∞`.

`schurTailOfTAlgOfEstimates` (`ToeplitzLocalization.lean`) proves it from (7) and (8),
following the word induction of Main Axler Zheng.tex:232-331; (7) is
`decayEstimateProof` and (8) is `integralEstimateProof`.
-/

noncomputable section

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:224-231 (Lemma B, localization for `T_alg`) -/
theorem schurTailOfTAlg {Q : ℂ → ℝ} (hQ : W₀ Q) (ρ : D → ℝ) (hρ : ScaleFor Q ρ)
    (S : H Q →L[ℂ] H Q) (hS : T_alg Q S) : schurTailSmall ρ (weightedOpKernel Q S) := by
  exact schurTailOfTAlgOfEstimates hQ ρ hρ S (decayEstimateProof hQ hρ)
    (integralEstimateProof hQ hρ) hS

end AxlerZhengPaper.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r9 · stated · Lemma B stated against `schurTailSmall`; open, blocked on eq:decay
-/
