import AxlerZhengPaper.Analysis.DistanceWeight
import AxlerZhengPaper.Analysis.TwistedDbar

/-!
# The distance-weighted ∂̄ estimate (B) on the disk

For `Q ∈ W₀` with admissible scale `ρ`, take `Φ = 2Q` on `𝔻`, so `λ = ΔΦ/4 = ΔQ/2 ≍ ρ⁻²`.
There is `ε₀ > 0` such that for every centre `a` and truncation `N ≥ 0` the weight
`ψ = ε₀ min(d_ρ(·, a), N)` satisfies the hypotheses of the twisted estimate
(`Complex.integral_norm_sq_mul_exp_sub_starProjection_le`). Hence, for `F ∈ L²(𝔻, e^{−2Q})`
with `∂̄F = g` weakly,
`∫ |(I − P)F|² e^{2ψ − 2Q} ≤ 4 ∫ |g|²/λ e^{2ψ − 2Q}` (`integral_distWeight_le`).

We call this estimate (B). It is stated for a finite truncation `N`, with no limit `N → ∞`.
The proofs of (6) and (7) apply it
with a fixed finite `N`, which removes the monotone-convergence step.
-/

noncomputable section
open MeasureTheory Metric Complex Laplacian ChainDist
open scoped NNReal

namespace AxlerZhengPaper.Analysis

theorem isOpen_D : IsOpen D := isOpen_ball

/-- PAPER: Main Axler Zheng.tex:48-58 (`λ = Φ_{zz̄} = ΔQ/2` for `Φ = 2Q`) -/
theorem laplacian_two_mul {Q : ℂ → ℝ} (hQ : ContDiffOn ℝ 2 Q D) {z : ℂ} (hz : z ∈ D) :
    Δ (fun w => 2 * Q w) z = 2 * Δ Q z := by
  have h : (fun w => 2 * Q w) = (2 : ℝ) • Q := by funext w; simp [smul_eq_mul]
  rw [h, InnerProductSpace.laplacian_smul (2 : ℝ) (hQ.contDiffAt (isOpen_D.mem_nhds hz)), smul_eq_mul]

/-- PAPER: Main Axler Zheng.tex:48-66 (`|ψ_z| ≤ √λ/2`)
With `ε₀ = 1/(6C)`, where `1/√ΔQ ≤ Cρ`, the distance weight satisfies `|ψ_z| ≤ √λ/2` on `𝔻`
for `λ = Δ(2Q)/4`. -/
theorem norm_dz_distWeight_le_sqrt {Q : ℂ → ℝ} (hQ : W₀ Q) {ρ : D → ℝ} (hpos : ∀ z, 0 < ρ z)
    {L : ℝ} (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 < L)
    (hb : BoundaryZero ρ) {C : ℝ} (hC : 0 < C)
    (hsc : ∀ z : D, 1 / Real.sqrt (Δ Q z.val) ≤ C * ρ z) (a : D) (N : ℝ) (z : D) :
    ‖dz (fun w => (distWeight ρ a (1 / (6 * C)) N w : ℂ)) z.val‖ ≤
      Real.sqrt (Δ (fun w => 2 * Q w) z.val / 4) / 2 := by
  have h1 := norm_dz_distWeight_le hpos hlip hL hb (a := a) (N := N)
    (by positivity : (0 : ℝ) ≤ 1 / (6 * C)) z
  refine h1.trans ?_
  rw [laplacian_two_mul hQ.1 z.2]
  have hΔ := hQ.2.1 z.val z.2
  have hρ := hpos z
  have hs := Real.sqrt_pos.2 hΔ
  -- `1 ≤ C ρ √ΔQ`, hence `1 ≤ C² ρ² ΔQ`
  have h2 : 1 ≤ C * ρ z * Real.sqrt (Δ Q z.val) := by
    have := hsc z
    rwa [div_le_iff₀ hs] at this
  have h3 : 1 ≤ (C * ρ z) ^ 2 * Δ Q z.val := by
    have := pow_le_pow_left₀ zero_le_one h2 2
    rwa [one_pow, mul_pow, Real.sq_sqrt hΔ.le] at this
  have hrhs : 2 * (1 / (6 * C)) / ρ z = 1 / (3 * C * ρ z) := by field_simp; ring
  rw [hrhs, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
  have hX : 0 < C * ρ z := by positivity
  rw [show (1 / (3 * C * ρ z) * 2) ^ 2 = 4 / (9 * (C * ρ z) ^ 2) by field_simp; ring,
    div_le_iff₀ (by positivity)]
  nlinarith

/-- PAPER: Main Axler Zheng.tex:81-100 (the estimate (B))
**The distance-weighted estimate (B).** For `Q ∈ W₀` with admissible scale `ρ` there is
`ε₀ > 0` such that for every centre `a`, truncation `N ≥ 0`, and `F ∈ L²(𝔻, e^{−2Q})` with
`∂̄F = g` weakly on `𝔻`, the weight `ψ = ε₀ min(d_ρ(·, a), N)` gives
`∫ |(I − P)F|² e^{2ψ − 2Q} ≤ 4 ∫ |g|²/λ e^{2ψ − 2Q}`, `λ = Δ(2Q)/4`. -/
theorem integral_distWeight_le {Q : ℂ → ℝ} (hQ : W₀ Q) {ρ : D → ℝ} (hρ : ScaleFor Q ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (a : D) (N : ℝ), 0 ≤ N → ∀ {F g : ℂ → ℂ}, HasWeakDbar D F g →
      ∀ hFL : MemLp F 2 (weightedMeasure volume D fun z => Real.exp (-(2 * Q z))),
      IntegrableOn
        (fun z => ‖g z‖ ^ 2 / (Δ (fun w => 2 * Q w) z / 4) * Real.exp (-(2 * Q z))) D →
      ∫ z in D, ‖(hFL.toLp F - (holomorphicL2 D fun w => 2 * Q w).topologicalClosure.starProjection
          (hFL.toLp F) : Lp ℂ 2 _) z‖ ^ 2 *
          Real.exp (2 * distWeight ρ a ε₀ N z - 2 * Q z) ≤
        4 * ∫ z in D, ‖g z‖ ^ 2 / (Δ (fun w => 2 * Q w) z / 4) *
          Real.exp (2 * distWeight ρ a ε₀ N z - 2 * Q z) := by
  obtain ⟨hpos, ⟨⟨L, hL, hlip⟩, hb, -⟩, c0, C0, -, hC0, hsc⟩ := hρ
  refine ⟨1 / (6 * C0), by positivity, fun a N hN F g hF hFL hg => ?_⟩
  have hΦ : ContDiffOn ℝ 2 (fun w => 2 * Q w) D := contDiffOn_const.mul hQ.1
  have hlam : ∀ z ∈ D, 0 < Δ (fun w => 2 * Q w) z := fun z hz => by
    rw [laplacian_two_mul hQ.1 hz]; have := hQ.2.1 z hz; positivity
  have hψz : ∀ᵐ z ∂volume.restrict D,
      ‖dz (fun w => (distWeight ρ a (1 / (6 * C0)) N w : ℂ)) z‖ ≤
        Real.sqrt (Δ (fun w => 2 * Q w) z / 4) / 2 :=
    ae_restrict_of_forall_mem isOpen_D.measurableSet fun z hz =>
      norm_dz_distWeight_le_sqrt hQ hpos hlip hL hb hC0 (fun z => (hsc z).2) a N ⟨z, hz⟩
  exact integral_norm_sq_mul_exp_sub_starProjection_le isOpen_D hΦ hlam hF hFL hg
    (distWeight_locallyLipschitzOn hpos hlip hL hb (by positivity))
    (fun z _ => abs_distWeight_le hpos (by positivity) hN z) hψz

end AxlerZhengPaper.Analysis
