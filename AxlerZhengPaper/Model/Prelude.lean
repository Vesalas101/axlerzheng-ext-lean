import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted Bergman operators

The submodule inherits the weighted integral norm and inner product. Holomorphic
representatives determine evaluation on the disk. Classical selection makes the
maps total while leaving their specifications to be proved from local estimates
and absolute continuity. Closedness must supply completeness for both the Riesz
and projection branches. None of these facts is required of the caller.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace AxlerZhengPaper

/-! ## Vocabulary -/

def D : Set ℂ := Metric.ball 0 1

def dA : Measure ℂ := ENNReal.ofReal (1 / Real.pi) • volume.restrict D

def BoundaryZero {E : Type*} [Norm E] (f : D → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ z : D, r < ‖z.val‖ → ‖f z‖ < ε

def L₀ (ρ : D → ℝ) : Prop :=
  (∃ L : ℝ, 0 < L ∧ ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) ∧
  BoundaryZero ρ ∧
  ∀ ε : ℝ, 0 < ε → ∃ E : Set D, IsCompact E ∧
    ∀ z w : D, z ∉ E → w ∉ E → |ρ z - ρ w| ≤ ε * ‖z.val - w.val‖

def W₀ (Q : ℂ → ℝ) : Prop :=
  ContDiffOn ℝ 2 Q D ∧ (∀ z ∈ D, 0 < Laplacian.laplacian Q z) ∧
  ∃ ρ : D → ℝ, (∀ z, 0 < ρ z) ∧ L₀ ρ ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : D,
      c * ρ z ≤ 1 / Real.sqrt (Laplacian.laplacian Q z.val) ∧
      1 / Real.sqrt (Laplacian.laplacian Q z.val) ≤ C * ρ z

def WeightedArea (Q : ℂ → ℝ) : Measure ℂ :=
  dA.withDensity fun z => ENNReal.ofReal (Real.exp (-2 * Q z))

def H (Q : ℂ → ℝ) : Submodule ℂ (Lp ℂ 2 (WeightedArea Q)) where
  carrier := {f | ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
    ⇑f =ᵐ[WeightedArea Q] g}
  zero_mem' := ⟨fun _ => 0, differentiableOn_const _, Lp.coeFn_zero ℂ 2 (WeightedArea Q)⟩
  add_mem' := fun {f h} ⟨g, hg, eg⟩ ⟨i, hi, ei⟩ =>
    ⟨g + i, hg.add hi, (Lp.coeFn_add f h).trans (eg.add ei)⟩
  smul_mem' := fun c f ⟨g, hg, eg⟩ =>
    ⟨c • g, hg.const_smul c, (Lp.coeFn_smul c f).trans
      (eg.mono fun _ e => congrArg (c • ·) e)⟩

def Evaluation (Q : ℂ → ℝ) (z : D) : H Q →L[ℂ] ℂ :=
  Classical.epsilon fun E : H Q →L[ℂ] ℂ =>
    ∀ (f : H Q) (g : ℂ → ℂ), DifferentiableOn ℂ g D →
      ⇑f.val =ᵐ[WeightedArea Q] g → E f = g z.val

def K (Q : ℂ → ℝ) (z : D) : H Q :=
  if _h : CompleteSpace (H Q) then
    (InnerProductSpace.toDual ℂ (H Q)).symm (Evaluation Q z)
  else 0

def k (Q : ℂ → ℝ) (z : D) : H Q := ‖K Q z‖⁻¹ • K Q z

def Pω (Q : ℂ → ℝ) : Lp ℂ 2 (WeightedArea Q) →L[ℂ] H Q :=
  if _h : CompleteSpace (H Q) then (H Q).orthogonalProjectionOnto else 0

def multiplication (Q : ℂ → ℝ) (φ : Lp ℂ ∞ dA) :
    Lp ℂ 2 (WeightedArea Q) →L[ℂ] Lp ℂ 2 (WeightedArea Q) :=
  Classical.epsilon fun M : Lp ℂ 2 (WeightedArea Q) →L[ℂ] Lp ℂ 2 (WeightedArea Q) =>
    ∀ f, ⇑(M f) =ᵐ[WeightedArea Q] fun z => φ z * f z

def T (Q : ℂ → ℝ) (φ : Lp ℂ ∞ dA) : H Q →L[ℂ] H Q :=
  (Pω Q).comp ((multiplication Q φ).comp (H Q).subtypeL)

def T_alg (Q : ℂ → ℝ) (S : H Q →L[ℂ] H Q) : Prop :=
  ∃ words : List (List (Lp ℂ ∞ dA)),
    S = (words.map fun word => (word.map (T Q)).prod).sum

/-- Mathlib is linear in the second slot. -/
def Berezin (Q : ℂ → ℝ) (S : H Q →L[ℂ] H Q) (z : D) : ℂ :=
  inner ℂ (k Q z) (S (k Q z))

/-! ## The quantity -/

/-- Cross-check Mathlib's IsCompactOperator against relative norm compactness
of the image of the closed unit ball. -/
theorem compactOperator_iff_compact_closure (Q : ℂ → ℝ) (S : H Q →L[ℂ] H Q) :
    IsCompactOperator S ↔ IsCompact (closure (S '' Metric.closedBall 0 1)) :=
  isCompactOperator_iff_isCompact_closure_image_closedBall S.toLinearMap zero_lt_one

end AxlerZhengPaper
