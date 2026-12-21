import AxlerZhengPaper.Model.Prelude
import AxlerZhengPaper.Model.Prior
import AxlerZhengPaper.Analysis.TheoremProof
import AxlerZhengPaper.Analysis.BergmanPointwiseBound
import AxlerZhengPaper.Analysis.LemmaALocalVanishing
import AxlerZhengPaper.Analysis.LemmaBSchurTails

/-!
# Vanishing Berezin transform implies compactness

The sufficiency half of the main theorem (Main Axler Zheng.tex:424): Lemma B supplies
the Schur-tail localization, Lemma A the local off-diagonal vanishing, and Lemma C
(`boundaryZeroCompactOfPointwiseBounds` in `TheoremProof.lean`) combines them with the
upper diagonal estimate into compactness.
-/

/-- PAPER: Main Axler Zheng.tex:424 (first paragraph of the proof of thm:main) -/
theorem AxlerZhengPaper.Analysis.berezinToCompactProof (hprior : Prior) (Q : ℂ → ℝ)
    (hQ : W₀ Q) (S : H Q →L[ℂ] H Q) (hS : T_alg Q S) :
    BoundaryZero (Berezin Q S) → IsCompactOperator S :=
  boundaryZeroCompactOfPointwiseBounds Q hQ S hS
    (fun ρ hρ => bergmanPointwiseBound hQ ρ hρ)
    (fun ρ hρ => localPairDecayOfBerezin hQ ρ hρ S)
    (fun ρ hρ hS' => schurTailOfTAlg hQ ρ hρ S hS')

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r9 · reduced · proved from `bergmanPointwiseBound` (closed) and Lemmas A, B (open)
  through `boundaryZeroCompactOfPointwiseBounds`
-/
