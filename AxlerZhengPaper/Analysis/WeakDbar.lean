import AxlerZhengPaper.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The weak ∂̄ equation

`HasWeakDbar Ω u g` says that `∂u/∂z̄ = g` on the open set `Ω` in the sense of
distributions: `u` and `g` are locally integrable on `Ω`, and
`∫ u ∂φ/∂z̄ = −∫ g φ` for every smooth `φ` with compact support in `Ω`.
Integrals are against Lebesgue measure on `ℂ`.
-/

open MeasureTheory
open scoped ContDiff

namespace Complex

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂u/∂z̄ = g` weakly on `Ω`. -/
def HasWeakDbar (Ω : Set ℂ) (u g : ℂ → ℂ) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn g Ω ∧
    ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z, u z * dzbar φ z = -∫ z, g z * φ z

end Complex
