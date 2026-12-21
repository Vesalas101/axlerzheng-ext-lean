import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# L² with a weight on a set

For a measure `ν`, a measurable set `s` and a weight `ρ` that is positive on `s`,
`weightedMeasure ν s ρ` is the measure `ρ · ν` restricted to `s`. This file converts membership
in `L²`, integrals, inner products and norms for this measure into integrals over `s` against `ν`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The measure `ρ · ν` restricted to `s`. -/
noncomputable def weightedMeasure (ν : Measure X) (s : Set X) (ρ : X → ℝ) : Measure X :=
  (ν.restrict s).withDensity fun x => ENNReal.ofReal (ρ x)

variable {ν : Measure X} {s : Set X} {ρ : X → ℝ}

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate) -/
theorem weightedMeasure_absolutelyContinuous : weightedMeasure ν s ρ ≪ ν.restrict s :=
  withDensity_absolutelyContinuous _ _

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate) -/
theorem absolutelyContinuous_weightedMeasure (hs : MeasurableSet s)
    (hρ : AEMeasurable ρ (ν.restrict s)) (hpos : ∀ x ∈ s, 0 < ρ x) :
    ν.restrict s ≪ weightedMeasure ν s ρ :=
  withDensity_absolutelyContinuous' hρ.ennreal_ofReal
    ((ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx => by simp [hpos x hx]))

variable {E : Type*} [NormedAddCommGroup E]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Integrals against the weighted measure. -/
theorem integral_weightedMeasure [NormedSpace ℝ E] (hs : MeasurableSet s) (hρ : AEMeasurable ρ (ν.restrict s))
    (hpos : ∀ x ∈ s, 0 < ρ x) (f : X → E) :
    ∫ x, f x ∂weightedMeasure ν s ρ = ∫ x in s, ρ x • f x ∂ν := by
  rw [weightedMeasure, show (fun x => ENNReal.ofReal (ρ x)) = fun x => ((ρ x).toNNReal : ℝ≥0∞)
    from rfl, integral_withDensity_eq_integral_smul₀ hρ.real_toNNReal]
  refine setIntegral_congr_fun hs fun x hx => ?_
  simp [NNReal.smul_def, Real.coe_toNNReal _ (hpos x hx).le]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Membership in `L²` of the weighted measure. -/
theorem memLp_two_weightedMeasure_iff (hs : MeasurableSet s) (hρ : AEMeasurable ρ (ν.restrict s))
    (hpos : ∀ x ∈ s, 0 < ρ x) {f : X → E} (hf : AEStronglyMeasurable f (ν.restrict s)) :
    MemLp f 2 (weightedMeasure ν s ρ) ↔ IntegrableOn (fun x => ρ x * ‖f x‖ ^ 2) s ν := by
  rw [memLp_two_iff_integrable_sq_norm (hf.mono_ac weightedMeasure_absolutelyContinuous),
    weightedMeasure, show (fun x => ENNReal.ofReal (ρ x)) = fun x => ((ρ x).toNNReal : ℝ≥0∞)
    from rfl, integrable_withDensity_iff_integrable_smul₀ hρ.real_toNNReal, IntegrableOn]
  refine integrable_congr ((ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx => ?_))
  simp [NNReal.smul_def, Real.coe_toNNReal _ (hpos x hx).le]

variable {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Inner product in `L²` of the weighted measure. -/
theorem inner_weightedMeasure (hs : MeasurableSet s) (hρ : AEMeasurable ρ (ν.restrict s))
    (hpos : ∀ x ∈ s, 0 < ρ x) (f g : Lp F 2 (weightedMeasure ν s ρ)) :
    ⟪f, g⟫_𝕜 = ∫ x in s, ρ x • ⟪f x, g x⟫_𝕜 ∂ν := by
  rw [L2.inner_def, integral_weightedMeasure hs hρ hpos]

include 𝕜 in
/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Squared norm in `L²` of the weighted measure. -/
theorem norm_sq_weightedMeasure (hs : MeasurableSet s) (hρ : AEMeasurable ρ (ν.restrict s))
    (hpos : ∀ x ∈ s, 0 < ρ x) (f : Lp F 2 (weightedMeasure ν s ρ)) :
    ‖f‖ ^ 2 = ∫ x in s, ρ x * ‖f x‖ ^ 2 ∂ν := by
  have h := inner_weightedMeasure (𝕜 := 𝕜) hs hρ hpos f f
  simp_rw [inner_self_eq_norm_sq_to_K, RCLike.real_smul_eq_coe_mul] at h
  norm_cast at h

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
A function that is square integrable on an open set against a continuous positive weight is
locally integrable there. -/
theorem locallyIntegrableOn_of_integrableOn_mul_sq [TopologicalSpace X] [OpensMeasurableSpace X]
    [T2Space X] [LocallyCompactSpace X] [IsFiniteMeasureOnCompacts ν] {f : X → E} (hs : IsOpen s)
    (hf : AEStronglyMeasurable f (ν.restrict s)) (hρc : ContinuousOn ρ s)
    (hpos : ∀ x ∈ s, 0 < ρ x) (hi : IntegrableOn (fun x => ρ x * ‖f x‖ ^ 2) s ν) :
    LocallyIntegrableOn f s ν := by
  refine (locallyIntegrableOn_iff hs.isLocallyClosed).2 fun k hks hk => ?_
  rcases k.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₀, hx₀, hmin⟩ := hk.exists_isMinOn hne (hρc.mono hks)
  have hm : 0 < ρ x₀ := hpos x₀ (hks hx₀)
  have hg : IntegrableOn (fun x => 1 + (ρ x₀)⁻¹ * (ρ x * ‖f x‖ ^ 2)) k ν :=
    (integrableOn_const (hk.measure_lt_top.ne)).add ((hi.mono_set hks).const_mul _)
  refine hg.mono' (hf.mono_measure (Measure.restrict_mono hks le_rfl))
    ((ae_restrict_iff' hk.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
  have hρx : ρ x₀ ≤ ρ x := hmin hx
  have h1 : ‖f x‖ ≤ 1 + ‖f x‖ ^ 2 := by nlinarith [norm_nonneg (f x)]
  have h2 : ‖f x‖ ^ 2 ≤ (ρ x₀)⁻¹ * (ρ x * ‖f x‖ ^ 2) := by
    calc ‖f x‖ ^ 2 = (ρ x₀)⁻¹ * (ρ x₀ * ‖f x‖ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hρx (sq_nonneg _)) (inv_nonneg.2 hm.le)
  linarith
