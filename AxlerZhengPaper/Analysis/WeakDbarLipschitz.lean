import AxlerZhengPaper.Analysis.WeightedDbarExistence
import AxlerZhengPaper.Analysis.LipschitzMollification

/-!
# Lipschitz test functions for ∂̄

Two identities proved for smooth (or `C²`) test functions extend to Lipschitz functions with
compact support in `Ω`, by mollification (`LipschitzWith.exists_contDiff_approx`) and dominated
convergence. Derivatives of a Lipschitz function are its Rademacher (a.e.) derivatives, read off
`fderiv`.

* `Complex.HasWeakDbar.integral_mul_dzbar_of_lipschitz`: the weak equation
  `∫ u ∂̄φ = −∫ g φ` for Lipschitz `φ`.
* `Complex.integral_laplacian_mul_norm_sq_le_of_lipschitz`: the coercive inequality
  `∫ λ |w|² e^{−Φ} ≤ ∫ |D w|² e^{−Φ}` for Lipschitz `w` (the coercive inequality (A)).
-/

open MeasureTheory Set Filter Metric ComplexConjugate Laplacian
open scoped Topology ContDiff NNReal

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate) -/
theorem norm_dz_le (f : ℂ → E) (z : ℂ) : ‖dz f z‖ ≤ ‖fderiv ℝ f z‖ := by
  have h1 := (fderiv ℝ f z).le_opNorm 1
  have h2 := (fderiv ℝ f z).le_opNorm I
  simp only [norm_one, norm_I, mul_one] at h1 h2
  have : ‖fderiv ℝ f z 1 - I • fderiv ℝ f z I‖ ≤ ‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z I‖ :=
    (norm_sub_le _ _).trans (by rw [norm_smul, norm_I, one_mul])
  rw [dz, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate) -/
theorem norm_dzbar_le (f : ℂ → E) (z : ℂ) : ‖dzbar f z‖ ≤ ‖fderiv ℝ f z‖ := by
  have h1 := (fderiv ℝ f z).le_opNorm 1
  have h2 := (fderiv ℝ f z).le_opNorm I
  simp only [norm_one, norm_I, mul_one] at h1 h2
  have : ‖fderiv ℝ f z 1 + I • fderiv ℝ f z I‖ ≤ ‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z I‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_I, one_mul])
  rw [dzbar, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate) -/
theorem continuous_dz_of_contDiff {f : ℂ → E} (hf : ContDiff ℝ 1 f) : Continuous (dz f) := by
  have h := hf.continuous_fderiv one_ne_zero
  exact continuous_const.smul ((h.clm_apply continuous_const).sub
    (continuous_const.smul (h.clm_apply continuous_const)))

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate) -/
theorem continuous_dzbar_of_contDiff {f : ℂ → E} (hf : ContDiff ℝ 1 f) :
    Continuous (dzbar f) := by
  have h := hf.continuous_fderiv one_ne_zero
  exact continuous_const.smul ((h.clm_apply continuous_const).add
    (continuous_const.smul (h.clm_apply continuous_const)))

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Wirtinger derivatives converge where the directional derivatives in `1` and `I` do. -/
theorem tendsto_dz_dzbar {ι : Type*} {l : Filter ι} {f : ι → ℂ → E} {f₀ : ℂ → E} {z : ℂ}
    (h1 : Tendsto (fun n => fderiv ℝ (f n) z 1) l (𝓝 (fderiv ℝ f₀ z 1)))
    (hI : Tendsto (fun n => fderiv ℝ (f n) z I) l (𝓝 (fderiv ℝ f₀ z I))) :
    Tendsto (fun n => dz (f n) z) l (𝓝 (dz f₀ z)) ∧
      Tendsto (fun n => dzbar (f n) z) l (𝓝 (dzbar f₀ z)) :=
  ⟨(h1.sub (hI.const_smul I)).const_smul _, (h1.add (hI.const_smul I)).const_smul _⟩

/-- Dominated convergence for functions vanishing off a compact set. -/
theorem tendsto_integral_of_compact {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {K : Set ℂ} (hK : IsCompact K) {F : ℕ → ℂ → F'} {f : ℂ → F'}
    (hF0 : ∀ n, ∀ z ∉ K, F n z = 0) (hf0 : ∀ z ∉ K, f z = 0)
    (hFm : ∀ n, AEStronglyMeasurable (F n) (volume.restrict K)) {bound : ℂ → ℝ}
    (hb : IntegrableOn bound K) (hbd : ∀ n, ∀ z ∈ K, ‖F n z‖ ≤ bound z)
    (hlim : ∀ᵐ z, Tendsto (fun n => F n z) atTop (𝓝 (f z))) :
    Tendsto (fun n => ∫ z, F n z) atTop (𝓝 (∫ z, f z)) := by
  have hKm := hK.measurableSet
  have e : (fun n => ∫ z, F n z) = fun n => ∫ z in K, F n z :=
    funext fun n => (setIntegral_eq_integral_of_forall_compl_eq_zero (hF0 n)).symm
  rw [e, ← setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
  exact tendsto_integral_of_dominated_convergence bound hFm hb
    (fun n => (ae_restrict_iff' hKm).2 (Eventually.of_forall (hbd n))) (ae_restrict_of_ae hlim)

variable {Ω : Set ℂ} {Φ : ℂ → ℝ}

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
**The weak `∂̄` equation tested on Lipschitz functions** with compact support in `Ω`. -/
theorem HasWeakDbar.integral_mul_dzbar_of_lipschitz (hΩ : IsOpen Ω) {u g : ℂ → ℂ}
    (hu : HasWeakDbar Ω u g) {φ : ℂ → ℂ} {C : ℝ≥0} (hφ : LipschitzWith C φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z, u z * dzbar φ z = -∫ z, g z * φ z := by
  obtain ⟨δ, hδ, hδΩ⟩ := hφc.isCompact.exists_cthickening_subset_open hΩ hφΩ
  set K := cthickening δ (tsupport φ)
  have hK : IsCompact K := hφc.isCompact.cthickening
  obtain ⟨fk, hs, hc, hsupp, hlip, hbd, hlim, hdlim⟩ := hφ.exists_contDiff_approx volume hφc hδ
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hui : IntegrableOn u K := hu.1.integrableOn_compact_subset hδΩ hK
  have hgi : IntegrableOn g K := hu.2.1.integrableOn_compact_subset hδΩ hK
  have hout : ∀ n, ∀ z ∉ K, z ∉ tsupport (fk n) := fun n z hz h => hz (hsupp n h)
  have hφout : ∀ z ∉ K, z ∉ tsupport φ := fun z hz h => hz (self_subset_cthickening _ h)
  have L1 : Tendsto (fun n => ∫ z, u z * dzbar (fk n) z) atTop (𝓝 (∫ z, u z * dzbar φ z)) := by
    refine tendsto_integral_of_compact hK
      (fun n z hz => by rw [dzbar_eq_zero_of_notMem_tsupport (hout n z hz), mul_zero])
      (fun z hz => by rw [dzbar_eq_zero_of_notMem_tsupport (hφout z hz), mul_zero])
      (fun n => hui.aestronglyMeasurable.mul
        (continuous_dzbar_of_contDiff ((hs n).of_le (by simp))).aestronglyMeasurable)
      (hui.norm.mul_const C) (fun n z _ => ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_dzbar_le _ _).trans
        (norm_fderiv_le_of_lipschitz ℝ (hlip n))) (norm_nonneg _)
    · filter_upwards [hdlim 1, hdlim I] with z h1 hI
      exact (tendsto_dz_dzbar h1 hI).2.const_mul _
  have L2 : Tendsto (fun n => ∫ z, g z * fk n z) atTop (𝓝 (∫ z, g z * φ z)) := by
    refine tendsto_integral_of_compact hK
      (fun n z hz => by rw [image_eq_zero_of_notMem_tsupport (hout n z hz), mul_zero])
      (fun z hz => by rw [image_eq_zero_of_notMem_tsupport (hφout z hz), mul_zero])
      (fun n => hgi.aestronglyMeasurable.mul (hs n).continuous.aestronglyMeasurable)
      (hgi.norm.mul_const B) (fun n z _ => ?_)
      (Eventually.of_forall fun z => (hlim z).const_mul _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbd B hB n z) (norm_nonneg _)
  have e : ∀ n, ∫ z, u z * dzbar (fk n) z = -∫ z, g z * fk n z := fun n =>
    hu.2.2 _ (hs n) (hc n) ((hsupp n).trans hδΩ)
  exact tendsto_nhds_unique (L1.congr e) L2.neg

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
**The coercive inequality (A) for Lipschitz functions** with compact support in `Ω`:
`∫ λ |w|² e^{−Φ} ≤ ∫ |D w|² e^{−Φ}` with `λ = ΔΦ/4`. -/
theorem integral_laplacian_mul_norm_sq_le_of_lipschitz (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ 2 Φ Ω) {w : ℂ → ℂ} {C : ℝ≥0} (hw : LipschitzWith C w)
    (hwc : HasCompactSupport w) (hwΩ : tsupport w ⊆ Ω) :
    ∫ z, Δ Φ z / 4 * ‖w z‖ ^ 2 * Real.exp (-Φ z) ≤
      ∫ z, ‖dbarAdjoint Φ w z‖ ^ 2 * Real.exp (-Φ z) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hwc.isCompact.exists_cthickening_subset_open hΩ hwΩ
  set K := cthickening δ (tsupport w)
  have hK : IsCompact K := hwc.isCompact.cthickening
  have hKm := hK.measurableSet
  obtain ⟨fk, hs, hc, hsupp, hlip, hbd, hlim, hdlim⟩ := hw.exists_contDiff_approx volume hwc hδ
  obtain ⟨B, hB⟩ := hw.continuous.bounded_above_of_compact_support hwc
  have hout : ∀ n, ∀ z ∉ K, z ∉ tsupport (fk n) := fun n z hz h => hz (hsupp n h)
  have hwout : ∀ z ∉ K, z ∉ tsupport w := fun z hz h => hz (self_subset_cthickening _ h)
  -- continuous coefficients, bounded on `K`
  have hlc : ContinuousOn (fun z => Δ Φ z / 4) K := (continuousOn_laplacian_div_four hΩ hΦ).mono hδΩ
  have hec : ContinuousOn (fun z => Real.exp (-Φ z)) K :=
    (Real.continuous_exp.comp_continuousOn hΦ.continuousOn.neg).mono hδΩ
  have hΦc : ContDiffOn ℝ (1 + 1) (fun w => (Φ w : ℂ)) Ω :=
    (show (2 : WithTop ℕ∞) = 1 + 1 by norm_num) ▸ ofRealCLM.contDiff.comp_contDiffOn hΦ
  have hΦz : ContinuousOn (dz fun w => (Φ w : ℂ)) K := ((hΦc.dz hΩ).continuousOn).mono hδΩ
  obtain ⟨Ll, hLl⟩ := hK.exists_bound_of_continuousOn hlc
  obtain ⟨Le, hLe⟩ := hK.exists_bound_of_continuousOn hec
  obtain ⟨LΦ, hLΦ⟩ := hK.exists_bound_of_continuousOn hΦz
  have hB0 : ∀ z, ‖w z‖ ≤ B := hB
  have hfk : ∀ n z, ‖fk n z‖ ≤ B := hbd B hB
  -- the coercive identity for the approximants
  have hle : ∀ n, ∫ z, Δ Φ z / 4 * ‖fk n z‖ ^ 2 * Real.exp (-Φ z) ≤
      ∫ z, ‖dbarAdjoint Φ (fk n) z‖ ^ 2 * Real.exp (-Φ z) := fun n => by
    rw [integral_norm_dbarAdjoint_sq hΩ hΦ ((hs n).of_le (by simp)).contDiffOn (hc n)
      ((hsupp n).trans hδΩ)]
    have : 0 ≤ ∫ z, ‖dzbar (fk n) z‖ ^ 2 * Real.exp (-Φ z) :=
      integral_nonneg fun z => by positivity
    linarith
  have L3 : Tendsto (fun n => ∫ z, Δ Φ z / 4 * ‖fk n z‖ ^ 2 * Real.exp (-Φ z)) atTop
      (𝓝 (∫ z, Δ Φ z / 4 * ‖w z‖ ^ 2 * Real.exp (-Φ z))) := by
    refine tendsto_integral_of_compact hK
      (fun n z hz => by simp [image_eq_zero_of_notMem_tsupport (hout n z hz)])
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport (hwout z hz)])
      (fun n => ((hlc.mul ((hs n).continuous.norm.pow 2).continuousOn).mul hec)
        |>.aestronglyMeasurable hKm)
      (integrableOn_const (hK.measure_lt_top.ne) (C := Ll * B ^ 2 * Le)) (fun n z hz => ?_)
      (Eventually.of_forall fun z => (((hlim z).norm.pow 2).const_mul _).mul_const _)
    rw [norm_mul, norm_mul, norm_pow, norm_norm]
    have h1 := hLl z hz
    have h2 := hLe z hz
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hfk n z) 2
    have h0 : 0 ≤ Ll := (norm_nonneg _).trans h1
    gcongr
  have L4 : Tendsto (fun n => ∫ z, ‖dbarAdjoint Φ (fk n) z‖ ^ 2 * Real.exp (-Φ z)) atTop
      (𝓝 (∫ z, ‖dbarAdjoint Φ w z‖ ^ 2 * Real.exp (-Φ z))) := by
    refine tendsto_integral_of_compact hK
      (fun n z hz => by simp [dbarAdjoint_eq_zero_of_notMem_tsupport (hout n z hz)])
      (fun z hz => by simp [dbarAdjoint_eq_zero_of_notMem_tsupport (hwout z hz)])
      (fun n => ((((ContDiffOn.dbarAdjoint (n := 0) hΩ (by simpa using hΦ.of_le one_le_two)
        (by simpa using ((hs n).of_le (by simp) : ContDiff ℝ 1 (fk n)).contDiffOn)).continuousOn.mono
          hδΩ).norm.pow 2).mul hec).aestronglyMeasurable hKm)
      (integrableOn_const (hK.measure_lt_top.ne) (C := (C + LΦ * B) ^ 2 * Le))
      (fun n z hz => ?_) ?_
    · rw [norm_mul, norm_pow, norm_norm]
      have hD : ‖dbarAdjoint Φ (fk n) z‖ ≤ C + LΦ * B := by
        rw [dbarAdjoint]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_neg]
          exact (norm_dz_le _ _).trans (norm_fderiv_le_of_lipschitz ℝ (hlip n))
        · rw [norm_mul]
          exact mul_le_mul (hLΦ z hz) (hfk n z) (norm_nonneg _)
            ((norm_nonneg _).trans (hLΦ z hz))
      have h2 := hLe z hz
      gcongr
    · filter_upwards [hdlim 1, hdlim I] with z h1 hI
      exact (((((tendsto_dz_dzbar h1 hI).1.neg).add
        (tendsto_const_nhds.mul (hlim z))).norm.pow 2).mul_const _)
  exact le_of_tendsto_of_tendsto' L3 L4 hle

end Complex
