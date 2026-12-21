import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth cutoffs with scaled derivative bounds

In a finite-dimensional real normed space there is a constant `K` such that every ball
`ball c r` carries a smooth cutoff `χ` with `0 ≤ χ ≤ 1`, `χ = 1` on `closedBall c (r/2)`,
`tsupport χ ⊆ closedBall c (3r/4)` and `‖Dχ‖ ≤ K/r` (`exists_cutoff_fderiv_le`).

The cutoff is a fixed bump function rescaled to the ball. The proofs of (6) and (7) use it
on a disk `D_a` of radius `t`: a smooth cutoff supported in `D_a`, between zero and one,
identically one on the half disk, with `|∇χ| ≲ 1/t`.
-/

open Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- PAPER: Main Axler Zheng.tex:83-96 (the cutoff `χ`)
**Scaled cutoffs.** One constant `K` bounds the derivatives of cutoffs on all balls,
after multiplying by the radius. -/
theorem exists_cutoff_fderiv_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : E) (r : ℝ), 0 < r → ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ closedBall c (r / 2), χ x = 1) ∧
      tsupport χ ⊆ closedBall c (3 / 4 * r) ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ K / r := by
  let φ : ContDiffBump (0 : E) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hφd : ContDiff ℝ 1 φ := φ.contDiff
  have hφc : Continuous (fderiv ℝ φ) := hφd.continuous_fderiv one_ne_zero
  have hcs : HasCompactSupport (fderiv ℝ φ) := φ.hasCompactSupport.fderiv ℝ
  obtain ⟨K₀, hK₀⟩ := hφc.norm.bddAbove_range_of_hasCompactSupport hcs.norm
  refine ⟨max K₀ 1, by positivity, fun c r hr => ?_⟩
  set A : E → E := fun x => r⁻¹ • (x - c) with hAdef
  refine ⟨fun x => φ (A x), φ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹),
    fun x => ⟨φ.nonneg, φ.le_one⟩, fun x hx => ?_, ?_, fun x => ?_⟩
  · apply φ.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, hAdef, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr)]
    rw [mem_closedBall, dist_eq_norm] at hx
    calc r⁻¹ * ‖x - c‖ ≤ r⁻¹ * (r / 2) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1 / 2 := by field_simp
  · refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have hx' : A x ∈ Function.support φ := hx
    rw [φ.support_eq, mem_ball, dist_zero_right, hAdef, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr)] at hx'
    rw [mem_closedBall, dist_eq_norm]
    have : ‖x - c‖ < 3 / 4 * r := by
      have h2 := mul_lt_mul_of_pos_left hx' hr
      rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_comm] at h2
    exact this.le
  · have hA : HasFDerivAt A (r⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).sub_const c).const_smul r⁻¹
    have hcomp := ((hφd.differentiable one_ne_zero) (A x)).hasFDerivAt.comp x hA
    rw [show (fun x => φ (A x)) = φ ∘ A from rfl, hcomp.fderiv]
    calc ‖(fderiv ℝ φ (A x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)‖
        ≤ ‖fderiv ℝ φ (A x)‖ * ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max K₀ 1 * r⁻¹ := by
          refine mul_le_mul ((hK₀ ⟨A x, rfl⟩).trans (le_max_left _ _)) ?_ (norm_nonneg _)
            (by positivity)
          refine (norm_smul_le (r⁻¹) (ContinuousLinearMap.id ℝ E)).trans ?_
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
          exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      _ = max K₀ 1 / r := by rw [div_eq_mul_inv]
