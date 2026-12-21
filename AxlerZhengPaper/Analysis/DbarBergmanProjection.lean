import AxlerZhengPaper.Analysis.DbarProjection
import AxlerZhengPaper.Model.Prelude

/-!
# The projection of the ∂̄ theory is the paper's Bergman projection

The weighted ∂̄ files work in `L²(Ω, e^{−Φ} dA)` with Lebesgue measure and project onto the
closure of `Complex.holomorphicL2 Ω Φ`. The paper works in `L²(𝔻, e^{−2Q} dA/π)` and projects onto
`H Q` with `Pω Q`. For `Ω = 𝔻` and `Φ = 2Q` the two measures differ by the factor `1/π`
(`weightedArea_eq_smul`), so the two `L²` spaces have the same elements and proportional inner
products, and the two projections agree almost everywhere (`starProjection_holomorphicL2_ae_eq_Pω`).
Hence `(I − P)F` in `Complex.integral_norm_sq_mul_exp_sub_starProjection_le` is `F − Pω F`.
-/

open MeasureTheory Set Filter ComplexConjugate InnerProductSpace Complex
open scoped InnerProductSpace ENNReal

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ}

/-- PAPER: Main Axler Zheng.tex:26-37 (the space and its projection; input to (7))
The paper's measure `e^{−2Q} dA` (normalized area) is `1/π` times the measure `e^{−2Q}` times
Lebesgue measure on the disk. -/
theorem weightedArea_eq_smul (Q : ℂ → ℝ) :
    WeightedArea Q = ENNReal.ofReal (1 / Real.pi) •
      weightedMeasure volume D fun z => Real.exp (-(2 * Q z)) := by
  rw [WeightedArea, dA, weightedMeasure, withDensity_smul_measure]
  congr 2
  funext z
  rw [neg_mul]

/-- PAPER: Main Axler Zheng.tex:26-37 -/
theorem memLp_weightedArea_iff {F : ℂ → ℂ} :
    MemLp F 2 (WeightedArea Q) ↔
      MemLp F 2 (weightedMeasure volume D fun z => Real.exp (-(2 * Q z))) := by
  rw [weightedArea_eq_smul]
  refine ⟨fun h => ?_, fun h => h.smul_measure ENNReal.ofReal_ne_top⟩
  have := h.smul_measure (c := ENNReal.ofReal Real.pi) ENNReal.ofReal_ne_top
  rwa [smul_smul, ← ENNReal.ofReal_mul Real.pi_pos.le, mul_one_div_cancel Real.pi_ne_zero,
    ENNReal.ofReal_one, one_smul] at this

/-- PAPER: Main Axler Zheng.tex:26-37 (input to (7))
**The projection of the ∂̄ theory for `Ω = 𝔻`, `Φ = 2Q` is the paper's `Pω`.** For `F` in
`L²(𝔻, e^{−2Q})`, the orthogonal projection onto the closure of the holomorphic subspace agrees
almost everywhere on `𝔻` with `Pω Q F`, provided `H Q` is complete. -/
theorem starProjection_holomorphicL2_ae_eq_Pω (hQ : ContinuousOn Q D) [hc : CompleteSpace (H Q)]
    {F : ℂ → ℂ} (hF : MemLp F 2 (weightedMeasure volume D fun z => Real.exp (-(2 * Q z)))) :
    (((holomorphicL2 D fun z => 2 * Q z).topologicalClosure.starProjection (hF.toLp F) :
        Lp ℂ 2 _) : ℂ → ℂ) =ᵐ[volume.restrict D]
      ((Pω Q ((memLp_weightedArea_iff.2 hF).toLp F) : H Q) : Lp ℂ 2 (WeightedArea Q)) := by
  set μ := weightedMeasure volume D fun z => Real.exp (-(2 * Q z)) with hμ
  set c := ENNReal.ofReal (1 / Real.pi)
  have hc0 : c ≠ 0 := by simp [c, Real.pi_pos]
  have hν : WeightedArea Q = c • μ := weightedArea_eq_smul Q
  have hm : MeasurableSet D := measurableSet_ball
  have hwm : AEMeasurable (fun z => Real.exp (-(2 * Q z))) (volume.restrict D) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hQ).neg).aemeasurable hm
  have hwp : ∀ z ∈ D, 0 < Real.exp (-(2 * Q z)) := fun z _ => Real.exp_pos _
  have hac : volume.restrict D ≪ μ := absolutelyContinuous_weightedMeasure hm hwm hwp
  have hae : ∀ {p : ℂ → Prop}, (∀ᵐ z ∂(WeightedArea Q), p z) ↔ ∀ᵐ z ∂μ, p z := by
    intro p; rw [hν]; simp [ae_iff, hc0]
  set Fν := (memLp_weightedArea_iff.2 hF).toLp F
  set p : H Q := Pω Q Fν with hpdef
  have hp : (p : Lp ℂ 2 (WeightedArea Q)) = (H Q).starProjection Fν := by
    simp [hpdef, Pω, hc]
  obtain ⟨h, hh, hph⟩ := p.2
  have hphμ : ((p : Lp ℂ 2 (WeightedArea Q)) : ℂ → ℂ) =ᵐ[μ] h := hae.1 hph
  have hhμ : MemLp h 2 μ :=
    (memLp_weightedArea_iff.1 (Lp.memLp (p : Lp ℂ 2 (WeightedArea Q)))).ae_eq hphμ
  have hhK : hhμ.toLp h ∈ holomorphicL2 D fun z => 2 * Q z := ⟨h, hh, hhμ.coeFn_toLp⟩
  -- `F − h` is orthogonal to the holomorphic subspace of `L²(μ)`
  have horth : ∀ w ∈ holomorphicL2 D (fun z => 2 * Q z), ⟪hF.toLp F - hhμ.toLp h, w⟫_ℂ = 0 := by
    rintro w ⟨k, hk, hwk⟩
    have hkμ : MemLp k 2 μ := (Lp.memLp w).ae_eq hwk
    have hkν : MemLp k 2 (WeightedArea Q) := memLp_weightedArea_iff.2 hkμ
    have hkH : hkν.toLp k ∈ H Q := ⟨k, hk, hkν.coeFn_toLp⟩
    have h0 := (H Q).starProjection_inner_eq_zero Fν _ hkH
    rw [← hp, L2.inner_def] at h0
    have e0 : ∫ z, ⟪(Fν - (p : Lp ℂ 2 (WeightedArea Q)) : Lp ℂ 2 _) z,
          (hkν.toLp k : Lp ℂ 2 (WeightedArea Q)) z⟫_ℂ ∂(WeightedArea Q) =
        c.toReal • ∫ z, conj (F z - h z) * k z ∂μ := by
      rw [← integral_smul_measure, ← hν]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub Fν (p : Lp ℂ 2 (WeightedArea Q)),
        (memLp_weightedArea_iff.2 hF).coeFn_toLp, hph, hkν.coeFn_toLp] with z h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, RCLike.inner_apply']
    have hcr : ((c.toReal : ℝ) : ℂ) ≠ 0 := by
      rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
      exact ofReal_ne_zero.2 (by positivity : (0 : ℝ) < 1 / Real.pi).ne'
    rw [e0, real_smul, mul_eq_zero] at h0
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (h0.resolve_left hcr)
    filter_upwards [Lp.coeFn_sub (hF.toLp F) (hhμ.toLp h), hF.coeFn_toLp, hhμ.coeFn_toLp, hwk]
      with z h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, RCLike.inner_apply']
  have horthK : ∀ w ∈ (holomorphicL2 D fun z => 2 * Q z).topologicalClosure,
      ⟪hF.toLp F - hhμ.toLp h, w⟫_ℂ = 0 := fun w hw => by
    have hS : holomorphicL2 D (fun z => 2 * Q z) ≤ LinearMap.ker
        ((innerSL ℂ (hF.toLp F - hhμ.toLp h) : Lp ℂ 2 μ →L[ℂ] ℂ) : Lp ℂ 2 μ →ₗ[ℂ] ℂ) :=
      fun w hw => by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
        exact horth w hw
    have := (holomorphicL2 D fun z => 2 * Q z).topologicalClosure_minimal hS
      (ContinuousLinearMap.isClosed_ker _) hw
    rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at this
  have : CompleteSpace (holomorphicL2 D fun z => 2 * Q z).topologicalClosure :=
    (holomorphicL2 D fun z => 2 * Q z).isClosed_topologicalClosure.completeSpace_coe
  have key : (holomorphicL2 D fun z => 2 * Q z).topologicalClosure.starProjection (hF.toLp F) =
      hhμ.toLp h :=
    ((holomorphicL2 D fun z => 2 * Q z).topologicalClosure.eq_starProjection_of_mem_of_inner_eq_zero
      ((holomorphicL2 D fun z => 2 * Q z).le_topologicalClosure hhK) horthK)
  rw [key]
  exact hac.ae_le (hhμ.coeFn_toLp.trans hphμ.symm)

end AxlerZhengPaper.Analysis
