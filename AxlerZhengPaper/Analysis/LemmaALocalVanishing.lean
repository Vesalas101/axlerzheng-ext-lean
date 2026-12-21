import AxlerZhengPaper.Analysis.TheoremProof
import AxlerZhengPaper.Analysis.LemmaAConditional
import AxlerZhengPaper.Analysis.DiagonalLowerProof

/-!
# Lemma A: local off-diagonal vanishing

If the Berezin transform of a bounded operator `S` vanishes at the boundary, then for
each fixed `R > 0` the normalized matrix coefficients `⟨S k_a, k_b⟩` with
`|b - a| ≤ R ρ(a)` tend to zero uniformly as `|a| → 1`.

`localPairDecayOfDiagonal` (`LemmaAConditional.lean`) proves it for every bounded `S`
from the diagonal estimate (6), and (6) is `diagonalEstimateProof`.
-/

noncomputable section

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:130-137 (Lemma A) -/
theorem localPairDecayOfBerezin {Q : ℂ → ℝ} (hQ : W₀ Q) (ρ : D → ℝ) (hρ : ScaleFor Q ρ)
    (S : H Q →L[ℂ] H Q) : BoundaryZero (Berezin Q S) → localPairDecay Q ρ S := by
  exact localPairDecayOfDiagonal hQ hρ (diagonalEstimateProof hQ hρ) S

end AxlerZhengPaper.Analysis

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r9 · stated · Lemma A stated against `localPairDecay`; open, blocked on the ∂̄ estimate
  and two-variable normal families
* proved · from `localPairDecayOfDiagonal` and `diagonalEstimateProof`
-/
