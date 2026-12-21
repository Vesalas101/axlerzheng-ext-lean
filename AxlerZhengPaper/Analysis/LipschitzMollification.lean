import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Smooth approximation of compactly supported Lipschitz functions

Let `f : G → F` be Lipschitz with compact support on a finite-dimensional real space `G` with an
additive Haar measure `μ`. Mollifying `f` with normalized bumps of radius `δ/(n+1)` gives smooth
functions `f n` that are `C`-Lipschitz, have compact support in the closed `δ`-thickening of the
support of `f`, converge to `f` everywhere, and whose derivatives in every fixed direction converge
to the (Rademacher) derivative of `f` almost everywhere (`LipschitzWith.exists_contDiff_approx`).

The key identity is `D_v (ρ ⋆ f) = ρ ⋆ D_v f`: differentiate under the integral sign, using that
`f` is differentiable almost everywhere (Rademacher).
-/

open MeasureTheory Set Filter Metric Function ContinuousLinearMap
open scoped Convolution Topology NNReal ContDiff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace LipschitzWith

/-- The bump of outer radius `r` and inner radius `r / 2`. -/
noncomputable def mollifierBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : G) :=
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩



/-- A normalized bump times a translate of a continuous function is integrable. -/
theorem integrable_normed_smul (φ : ContDiffBump (0 : G)) {g : G → F} (hg : Continuous g) (x : G) :
    Integrable (fun y => φ.normed μ y • g (x - y)) μ :=
  (φ.continuous_normed.smul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (φ.hasCompactSupport_normed.smul_right)

/-- Mollification does not increase a uniform bound. -/
theorem norm_normed_convolution_le (φ : ContDiffBump (0 : G)) {g : G → F} {B : ℝ}
    (hg : ∀ x, ‖g x‖ ≤ B) (x : G) :
    ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x‖ ≤ B := by
  rw [convolution_def]
  calc ‖∫ y, lsmul ℝ ℝ (φ.normed μ y) (g (x - y)) ∂μ‖
      ≤ ∫ y, φ.normed μ y * B ∂μ := by
        refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const B)
          (Eventually.of_forall fun y => ?_)
        rw [lsmul_apply, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hg _) (φ.nonneg_normed y)
    _ = B := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- Mollification preserves a Lipschitz constant. -/
theorem lipschitzWith_normed_convolution (φ : ContDiffBump (0 : G)) {g : G → F} {C : ℝ≥0}
    (hg : LipschitzWith C g) : LipschitzWith C (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  simp only [convolution_def, lsmul_apply, dist_eq_norm]
  rw [← integral_sub (integrable_normed_smul φ hg.continuous x)
    (integrable_normed_smul φ hg.continuous x')]
  calc ‖∫ y, (φ.normed μ y • g (x - y) - φ.normed μ y • g (x' - y)) ∂μ‖
      ≤ ∫ y, φ.normed μ y * (C * ‖x - x'‖) ∂μ := by
        refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
          (Eventually.of_forall fun y => ?_)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y)]
        refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed y)
        have := hg.dist_le_mul (x - y) (x' - y)
        rwa [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] at this
    _ = C * ‖x - x'‖ := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- `D_v (ρ ⋆ f) = ρ ⋆ D_v f` for Lipschitz `f`. -/
theorem fderiv_normed_convolution_apply [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (φ : ContDiffBump (0 : G)) {g : G → F} {C : ℝ≥0}
    (hg : LipschitzWith C g) (x v : G) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x v =
      (φ.normed μ ⋆[lsmul ℝ ℝ, μ] fun y => fderiv ℝ g y v) x := by
  set ρ := φ.normed μ
  have hsmooth : ContDiff ℝ 1 (ρ ⋆[lsmul ℝ ℝ, μ] g) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
      hg.continuous.locallyIntegrable
  -- the derivative of `t ↦ (ρ ⋆ g)(x + t v)` at `0`, computed two ways
  have h1 : HasDerivAt (fun t : ℝ => (ρ ⋆[lsmul ℝ ℝ, μ] g) (x + t • v))
      (fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] g) x v) 0 := by
    have hd : HasFDerivAt (ρ ⋆[lsmul ℝ ℝ, μ] g) (fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] g) x)
        (x + (0 : ℝ) • v) := by
      simpa using (hsmooth.differentiable one_ne_zero x).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact hd.comp_hasDerivAt (0 : ℝ) hl
  have hae : ∀ᵐ y ∂μ, DifferentiableAt ℝ g (x - y) :=
    (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae hg.ae_differentiableAt
  have h2 := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (x₀ := (0 : ℝ))
    (F := fun t y => ρ y • g (x + t • v - y))
    (F' := fun y => ρ y • fderiv ℝ g (x - y) v)
    (bound := fun y => ρ y * (C * ‖v‖)) (s := univ) univ_mem
    (Eventually.of_forall fun t => (integrable_normed_smul φ hg.continuous (x + t • v)).1)
    (by simpa using integrable_normed_smul φ hg.continuous x)
    ((φ.continuous_normed.aestronglyMeasurable).smul
      ((measurable_fderiv_apply_const ℝ g v).comp (measurable_const.sub measurable_id)
        |>.aestronglyMeasurable))
    (Eventually.of_forall fun y => by
      refine LipschitzOnWith.of_dist_le_mul fun t _ t' _ => ?_
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed y),
        Real.coe_nnabs, abs_of_nonneg (mul_nonneg (φ.nonneg_normed y) (by positivity)),
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed y)
      have := hg.dist_le_mul (x + t • v - y) (x + t' • v - y)
      rw [dist_eq_norm, dist_eq_norm] at this
      refine this.trans (le_of_eq ?_)
      rw [show x + t • v - y - (x + t' • v - y) = (t - t') • v by module, norm_smul,
        Real.norm_eq_abs, Real.dist_eq]; ring)
    (φ.integrable_normed.mul_const _)
    (hae.mono fun y hy => by
      have hl : HasDerivAt (fun t : ℝ => x + t • v - y) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).sub_const y
      have hy' : HasFDerivAt g (fderiv ℝ g (x - y)) (x + (0 : ℝ) • v - y) := by
        simpa using hy.hasFDerivAt
      exact (hy'.comp_hasDerivAt (0 : ℝ) hl).const_smul (ρ y))
  have h1' : HasDerivAt (fun t : ℝ => ∫ y, ρ y • g (x + t • v - y) ∂μ)
      (fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] g) x v) 0 := by
    simpa [convolution_def] using h1
  rw [h1'.unique h2.2, convolution_def]
  rfl

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
**Smooth approximation of a compactly supported Lipschitz function.** Smooth functions with
compact support in the closed `δ`-thickening of `tsupport f`, with the same Lipschitz constant and
uniform bound, converging to `f` everywhere and with directional derivatives converging to those
of `f` almost everywhere. -/
theorem exists_contDiff_approx [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure G) [μ.IsAddHaarMeasure] {f : G → F} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hfc : HasCompactSupport f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ fk : ℕ → G → F, (∀ n, ContDiff ℝ ∞ (fk n)) ∧ (∀ n, HasCompactSupport (fk n)) ∧
      (∀ n, tsupport (fk n) ⊆ cthickening δ (tsupport f)) ∧ (∀ n, LipschitzWith C (fk n)) ∧
      (∀ B : ℝ, (∀ x, ‖f x‖ ≤ B) → ∀ n x, ‖fk n x‖ ≤ B) ∧
      (∀ x, Tendsto (fun n => fk n x) atTop (𝓝 (f x))) ∧
      (∀ v, ∀ᵐ x ∂μ, Tendsto (fun n => fderiv ℝ (fk n) x v) atTop (𝓝 (fderiv ℝ f x v))) := by
  have hr : ∀ n : ℕ, 0 < δ / (n + 1) := fun n => div_pos hδ (Nat.cast_add_one_pos n)
  set φ : ℕ → ContDiffBump (0 : G) := fun n => mollifierBump (δ / (n + 1)) (hr n)
  have hφr : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul δ
    simpa [φ, mollifierBump, div_eq_mul_inv] using this
  set fk : ℕ → G → F := fun n => (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hsupp : ∀ n, tsupport (fk n) ⊆ cthickening δ (tsupport f) := by
    intro n
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hx
    rw [(φ n).support_normed_eq] at ha
    refine mem_cthickening_of_dist_le _ b δ _ (subset_tsupport f hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    have : ‖a‖ < δ / (n + 1) := by simpa [φ, mollifierBump] using ha
    exact this.le.trans (div_le_self hδ.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
  refine ⟨fk, fun n => ?_, fun n => ?_, hsupp, fun n => lipschitzWith_normed_convolution _ hf,
    fun B hB n x => norm_normed_convolution_le _ hB x,
    fun x => ContDiffBump.convolution_tendsto_right_of_continuous hφr hf.continuous x, fun v => ?_⟩
  · exact (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ n).contDiff_normed hf.continuous.locallyIntegrable
  · exact (hfc.isCompact.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) (hsupp n)
  · have hgm : AEStronglyMeasurable (fun y => fderiv ℝ f y v) μ :=
      (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
    have hgi : LocallyIntegrable (fun y => fderiv ℝ f y v) μ :=
      (memLp_top_of_bound hgm (C * ‖v‖) (Eventually.of_forall fun y =>
        (le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf)
          (norm_nonneg v)))).locallyIntegrable le_top
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hφr
      (Eventually.of_forall fun n => by simp [φ, mollifierBump]; linarith [hr n]) hgi] with x hx
    simpa only [fk, fderiv_normed_convolution_apply _ hf] using hx

end LipschitzWith
