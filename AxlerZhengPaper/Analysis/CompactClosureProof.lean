import AxlerZhengPaper.Model.Prelude
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity

namespace AxlerZhengPaper.Analysis

/-- Proof-side owner for `AxlerZhengPaper.compactOperator_iff_compact_closure`. -/
theorem compactClosureProof (Q : ℂ → ℝ) (S : H Q →L[ℂ] H Q) :
    IsCompactOperator S ↔ IsCompact (closure (S '' Metric.closedBall 0 1)) := by
  exact isCompactOperator_iff_isCompact_closure_image_closedBall S.toLinearMap zero_lt_one

end AxlerZhengPaper.Analysis
