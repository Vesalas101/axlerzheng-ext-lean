import AxlerZhengPaper.Analysis.KernelEstimates
import AxlerZhengPaper.Analysis.LemmaCCompactness
import AxlerZhengPaper.Analysis.LemmaAConditional
import AxlerZhengPaper.Analysis.ToeplitzLocalization
import AxlerZhengPaper.Analysis.IntegralEstimateProof

/-! # Conditional sufficiency for Theorem 1

This assembly is independent of the unfinished proof modules for A and B.
Both arguments are specialized to the same weight, scale and operator.
-/

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:130-137,224-231,333-341,422-424
Lemma A uses (6) and Lemma B uses (7) and (8). Only B needs membership
in the Toeplitz algebra. Both implications remain explicit inputs. -/
theorem berezinToCompactOfConditionalLemmas {Q : ℂ → ℝ} (hQ : W₀ Q)
    {ρ : D → ℝ} (hρ : ScaleFor Q ρ) {S : H Q →L[ℂ] H Q} (hS : T_alg Q S)
    (hdiag : DiagonalEstimate Q ρ) (hdecay : DecayEstimate Q ρ) (hint : IntegralEstimate Q)
    (lemmaA : DiagonalEstimate Q ρ → BoundaryZero (Berezin Q S) → localPairDecay Q ρ S)
    (lemmaB : DecayEstimate Q ρ → IntegralEstimate Q → T_alg Q S →
      schurTailSmall ρ (weightedOpKernel Q S)) :
    BoundaryZero (Berezin Q S) → IsCompactOperator S :=
  boundaryZeroCompactOfLocalization hQ hρ (lemmaA hdiag) (lemmaB hdecay hint hS)

/-- PAPER: Main Axler Zheng.tex:38-46,422-424
Sufficiency in Theorem 1 for one admissible scale, assuming only the kernel
estimates (6), (7) and (8): Lemma A is `localPairDecayOfDiagonal` and Lemma B
is `schurTailOfTAlgOfEstimates`. -/
theorem berezinToCompactOfKernelEstimates {Q : ℂ → ℝ} (hQ : W₀ Q)
    {ρ : D → ℝ} (hρ : ScaleFor Q ρ) {S : H Q →L[ℂ] H Q} (hS : T_alg Q S)
    (hdiag : DiagonalEstimate Q ρ) (hdecay : DecayEstimate Q ρ) (hint : IntegralEstimate Q) :
    BoundaryZero (Berezin Q S) → IsCompactOperator S :=
  berezinToCompactOfConditionalLemmas hQ hρ hS hdiag hdecay hint
    (fun h hB => localPairDecayOfDiagonal hQ hρ h S hB)
    (fun hd hi hT => schurTailOfTAlgOfEstimates hQ ρ hρ S hd hi hT)

/-- PAPER: Main Axler Zheng.tex:38-46,97-100,422-424
Sufficiency in Theorem 1 for one admissible scale, assuming only (6) and (7):
the integral estimate (8) is discharged by `integralEstimateOfDecay`. -/
theorem berezinToCompactOfDiagonalDecay {Q : ℂ → ℝ} (hQ : W₀ Q)
    {ρ : D → ℝ} (hρ : ScaleFor Q ρ) {S : H Q →L[ℂ] H Q} (hS : T_alg Q S)
    (hdiag : DiagonalEstimate Q ρ) (hdecay : DecayEstimate Q ρ) :
    BoundaryZero (Berezin Q S) → IsCompactOperator S :=
  berezinToCompactOfKernelEstimates hQ hρ hS hdiag hdecay (integralEstimateOfDecay hQ hρ hdecay)

end AxlerZhengPaper.Analysis
