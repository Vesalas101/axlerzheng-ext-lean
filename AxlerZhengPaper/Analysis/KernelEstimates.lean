import AxlerZhengPaper.Analysis.TheoremProof

/-! # Kernel estimates for the weighted Bergman space

These propositions are explicit hypotheses for a fixed weight and admissible
scale. The projection kernel B is the weighted operator kernel of the identity.
-/

open MeasureTheory
open scoped ENNReal

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:83-86
The lower inequality in (6), separated from the existing upper bound. -/
def DiagonalLowerEstimate (Q : ℂ → ℝ) (ρ : D → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z : D,
    c / ρ z ≤ Real.exp (-Q z.val) * ‖K Q z‖

/-- PAPER: Main Axler Zheng.tex:83-86
Both inequalities in (6) after multiplying the kernel norm by exp(−Q(z)). -/
def DiagonalEstimate (Q : ℂ → ℝ) (ρ : D → ℝ) : Prop :=
  DiagonalLowerEstimate Q ρ ∧
    ∃ C : ℝ, 0 < C ∧ ∀ z : D,
      Real.exp (-Q z.val) * ‖K Q z‖ ≤ C / ρ z

/-- PAPER: Main Axler Zheng.tex:87-96
Off-diagonal decay (7) for every positive real exponent. -/
def DecayEstimate (Q : ℂ → ℝ) (ρ : D → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ z w : D, z ≠ w →
    ‖weightedOpKernel Q (1 : H Q →L[ℂ] H Q) z w‖ ≤
      C / (ρ z * ρ w) * (min (ρ z) (ρ w) / ‖z.val - w.val‖) ^ M

/-- PAPER: Main Axler Zheng.tex:97-100
The uniform row integral bound (8) for normalized area on the disk. -/
def IntegralEstimate (Q : ℂ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : D,
    (∫⁻ w, ‖weightedOpKernel Q (1 : H Q →L[ℂ] H Q) z w‖ₑ
      ∂(dA.comap (Subtype.val : D → ℂ))) ≤ ENNReal.ofReal C

end AxlerZhengPaper.Analysis
