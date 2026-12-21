import AxlerZhengPaper.Analysis.WeakDbar
import AxlerZhengPaper.Analysis.DbarIntegrationByParts
import AxlerZhengPaper.Analysis.AreaSubMeanValue
import AxlerZhengPaper.Analysis.Montel
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.MeanValue

/-!
# Weyl's lemma for ∂̄

A locally integrable function `u` with `∂u/∂z̄ = 0` weakly on an open set `Ω ⊆ ℂ` agrees almost
everywhere on `Ω` with a holomorphic function (`Complex.HasWeakDbar.exists_differentiableOn_ae_eq`).

Proof by mollification and mean estimates. Near a point, the mollifications `ψ_ε ⋆ u` are
holomorphic, because their `∂̄` is the weak `∂̄` of `u` tested against a translate of `ψ_ε`. The
area sub-mean-value inequality and `‖ψ_ε ⋆ u‖₁ ≤ ‖u‖₁` bound them locally uniformly, so Montel's
theorem gives a subsequence converging locally uniformly to a holomorphic `F`. The mollifications
also converge to `u` almost everywhere (Lebesgue differentiation), so `u = F` almost everywhere.
Local representatives agree on overlaps by continuity and glue.
-/

open MeasureTheory Set Filter Metric Topology ComplexConjugate
open scoped ENNReal ContDiff Convolution

namespace Complex

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Cauchy–Riemann: a real-differentiable function with `∂f/∂z̄ = 0` is complex differentiable. -/
theorem differentiableAt_of_dzbar_eq_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (h : dzbar f z = 0) : DifferentiableAt ℂ f z := by
  rw [differentiableAt_iff_restrictScalars ℝ hf]
  have hI : fderiv ℝ f z I = I * fderiv ℝ f z 1 := by
    simp only [dzbar, smul_eq_mul] at h
    have h2 : fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0 := by
      have := congrArg (fun x => 2 * x) h
      simpa [← mul_assoc] using this
    linear_combination (-I) * h2 + fderiv ℝ f z I * I_sq
  refine ⟨ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (fderiv ℝ f z 1),
    ContinuousLinearMap.ext fun v => ?_⟩
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
    apply Complex.ext <;> simp
  rw [show fderiv ℝ f z v = fderiv ℝ f z ((v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I) by rw [← hv],
    map_add, map_smul, map_smul, hI, real_smul, real_smul]
  conv_lhs => rw [← re_add_im v]
  ring

end Complex

namespace MeasureTheory

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Young's inequality in `L¹` for a probability density: `‖ψ ⋆ w‖₁ ≤ ‖w‖₁`. -/
theorem lintegral_enorm_convolution_le {ψ : ℂ → ℝ} (hψ0 : ∀ x, 0 ≤ ψ x) (hψm : Measurable ψ)
    (hψ1 : ∫⁻ x, ENNReal.ofReal (ψ x) = 1) {w : ℂ → ℂ} (hw : Measurable w) :
    ∫⁻ x, ‖(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖ₑ ≤ ∫⁻ x, ‖w x‖ₑ := by
  have hm : Measurable (Function.uncurry fun x t => ENNReal.ofReal (ψ t) * ‖w (x - t)‖ₑ) :=
    (ENNReal.measurable_ofReal.comp (hψm.comp measurable_snd)).mul
      (hw.comp (measurable_fst.sub measurable_snd)).enorm
  calc ∫⁻ x, ‖(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖ₑ
      ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (ψ t) * ‖w (x - t)‖ₑ := lintegral_mono fun x => by
        rw [convolution_def]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
        rw [ContinuousLinearMap.lsmul_apply, enorm_smul, Real.enorm_eq_ofReal (hψ0 t)]
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (ψ t) * ‖w (x - t)‖ₑ := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t, ENNReal.ofReal (ψ t) * ∫⁻ x, ‖w x‖ₑ := lintegral_congr fun t => by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [sub_eq_add_neg]
        rw [lintegral_add_right_eq_self (fun x => ‖w x‖ₑ) (-t)]
    _ = (∫⁻ t, ENNReal.ofReal (ψ t)) * ∫⁻ x, ‖w x‖ₑ :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hψm)
    _ = ∫⁻ x, ‖w x‖ₑ := by rw [hψ1, one_mul]

end MeasureTheory

namespace Complex

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Area sub-mean-value inequality for the modulus of a holomorphic function:
`π s² |f(y)| ≤ ∫_{D(y,s)} |f|`. -/
theorem ofReal_mul_norm_le_lintegral_ball {f : ℂ → ℂ} {y : ℂ} {s : ℝ} (hs : 0 < s)
    (hf : DifferentiableOn ℂ f (closedBall y s)) :
    ENNReal.ofReal (Real.pi * s ^ 2 * ‖f y‖) ≤ ∫⁻ w in ball y s, ENNReal.ofReal ‖f w‖ := by
  refine AxlerZhengPaper.Analysis.ofReal_mul_le_lintegral_ball hs hf.continuousOn.norm
    (fun _ _ => norm_nonneg _) fun t ht => ?_
  have hd : DiffContOnCl ℂ f (ball y |t|) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (abs_pos.2 ht.1.ne').ne', abs_of_pos ht.1]
    exact hf.mono (closedBall_subset_closedBall ht.2.le)
  calc ‖f y‖ = ‖Real.circleAverage f y t‖ := by rw [hd.circleAverage]
    _ ≤ Real.circleAverage (fun z => ‖f z‖) y t := Real.norm_circleAverage_le_circleAverage_norm

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The mollification `ψ ⋆ w` of a locally integrable `w` by a smooth compactly supported real `ψ`
is real differentiable, and its `∂̄` at `x` is minus the pairing of `w` with `∂̄` of the test
function `t ↦ ψ(x − t)`. -/
theorem dzbar_convolution {ψ : ℂ → ℝ} (hψc : HasCompactSupport ψ) (hψ : ContDiff ℝ 1 ψ)
    {w : ℂ → ℂ} (hw : LocallyIntegrable w) (x : ℂ) :
    HasFDerivAt (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w)
      (fderiv ℝ (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x) x ∧
    dzbar (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x =
      -∫ t, w t * dzbar (fun t => ((ψ (x - t) : ℝ) : ℂ)) t := by
  set L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  rw [← convolution_flip]
  have hd := hψc.hasFDerivAt_convolution_right L.flip hw hψ x
  refine ⟨hd.differentiableAt.hasFDerivAt, ?_⟩
  have hD : ∀ v : ℂ, fderiv ℝ (w ⋆[L.flip, volume] ψ) x v =
      ∫ t, (fderiv ℝ ψ (x - t) v : ℂ) * w t := fun v => by
    rw [hd.fderiv, convolution_precompR_apply L.flip hw (hψc.fderiv ℝ)
      (hψ.continuous_fderiv one_ne_zero) x v, convolution_def]
    congr 1
  have hi : ∀ v : ℂ, Integrable fun t => (fderiv ℝ ψ (x - t) v : ℂ) * w t := fun v => by
    have := (hψc.fderiv_apply (𝕜 := ℝ) v).convolutionExists_right L.flip hw
      ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp [L, real_smul]
  have hφ : ∀ t, dzbar (fun t => ((ψ (x - t) : ℝ) : ℂ)) t =
      -((1 / 2 : ℂ) * ((fderiv ℝ ψ (x - t) 1 : ℂ) + I * (fderiv ℝ ψ (x - t) I : ℂ))) := by
    intro t
    have h1 : HasFDerivAt (fun t => x - t) (-ContinuousLinearMap.id ℝ ℂ) t :=
      (hasFDerivAt_id t).const_sub x
    have h2 := (ofRealCLM.hasFDerivAt.comp t
      (((hψ.differentiable one_ne_zero) (x - t)).hasFDerivAt.comp t h1))
    rw [show (fun t => ((ψ (x - t) : ℝ) : ℂ)) = ⇑ofRealCLM ∘ ψ ∘ HSub.hSub x from rfl,
      dzbar_eq_of_hasFDerivAt h2]
    simp [ContinuousLinearMap.comp_apply]
    ring
  rw [dzbar, hD, hD, smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_add (hi 1)
    ((hi I).const_mul I), ← integral_const_mul, ← integral_neg]
  congr 1; funext t
  rw [hφ]; ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Weyl's lemma for `∂̄` on a disk: if `∂u/∂z̄ = 0` weakly on `Ω ⊇ D̄(x₀, R)`, then `u` agrees almost
everywhere on `D(x₀, R/4)` with a function holomorphic there. -/
theorem HasWeakDbar.exists_differentiableOn_ball_ae_eq {Ω : Set ℂ} {u : ℂ → ℂ}
    (hu : HasWeakDbar Ω u 0) {x₀ : ℂ} {R : ℝ} (hR : 0 < R) (hΩ : closedBall x₀ R ⊆ Ω) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball x₀ (R / 4)) ∧
      u =ᵐ[volume.restrict (ball x₀ (R / 4))] F := by
  -- an integrable, strongly measurable truncation `w` of `u`
  have hvi : Integrable ((closedBall x₀ R).indicator u) :=
    (hu.1.integrableOn_compact_subset hΩ (isCompact_closedBall x₀ R)).integrable_indicator
      measurableSet_closedBall
  set w := hvi.1.mk _ with hwdef
  have hwm : StronglyMeasurable w := hvi.1.stronglyMeasurable_mk
  have hvw : (closedBall x₀ R).indicator u =ᵐ[volume] w := hvi.1.ae_eq_mk
  have hwi : Integrable w := hvi.congr hvw
  -- mollifiers of radius `ε n ≤ R/8`, `ε n → 0`
  set ε : ℕ → ℝ := fun n => R / 8 * (1 / ((n : ℝ) + 1)) with hε
  have hεp : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n ≤ R / 8 := fun n =>
    mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
  have hεt : Tendsto ε atTop (𝓝 0) := by
    show Tendsto (fun n : ℕ => R / 8 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R / 8)
  set b : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨ε n / 2, ε n, half_pos (hεp n), half_lt_self (hεp n)⟩ with hb
  set Fn : ℕ → ℂ → ℂ := fun n =>
    (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w with hFn
  -- the mollifications converge to `w` almost everywhere
  have hae : ∀ᵐ x, Tendsto (fun n => Fn n x) atTop (𝓝 (w x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hεt
      (Eventually.of_forall fun n => by simp only [hb]; linarith) hwi.locallyIntegrable
  -- they are holomorphic on `D(x₀, R/2)`
  have hhol : ∀ n, DifferentiableOn ℂ (Fn n) (ball x₀ (R / 2)) := by
    intro n x hx
    obtain ⟨hF, hdz⟩ := dzbar_convolution ((b n).hasCompactSupport_normed (μ := volume))
      ((b n).contDiff_normed (μ := volume) (n := 1)) hwi.locallyIntegrable x
    refine (differentiableAt_of_dzbar_eq_zero hF.differentiableAt ?_).differentiableWithinAt
    rw [hdz, neg_eq_zero]
    set φ : ℂ → ℂ := fun t => (((b n).normed volume (x - t) : ℝ) : ℂ) with hφ
    have hsupp : Function.support φ ⊆ ball x (ε n) := fun t ht => by
      have : x - t ∈ Function.support ((b n).normed volume) := fun h => ht (by simp [hφ, h])
      rw [(b n).support_normed_eq, mem_ball_zero_iff] at this
      rw [mem_ball, dist_comm, dist_eq_norm]; exact this
    have hts : tsupport φ ⊆ closedBall x (ε n) :=
      closure_minimal (hsupp.trans ball_subset_closedBall) isClosed_closedBall
    have htR : tsupport φ ⊆ closedBall x₀ R := hts.trans (closedBall_subset_closedBall' (by
      have := mem_ball.1 hx; linarith [hεle n]))
    have hφs : ContDiff ℝ ∞ φ := ofRealCLM.contDiff.comp
      (((b n).contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id))
    have hweak := hu.2.2 φ hφs
      (IsCompact.of_isClosed_subset (isCompact_closedBall x (ε n)) (isClosed_tsupport _) hts)
      (htR.trans hΩ)
    calc ∫ t, w t * dzbar φ t = ∫ t, u t * dzbar φ t := by
          refine integral_congr_ae (hvw.mono fun t ht => ?_)
          by_cases h : t ∈ tsupport φ
          · show w t * _ = u t * _
            rw [← ht, indicator_of_mem (htR h)]
          · show w t * _ = u t * _
            rw [dzbar_eq_zero_of_notMem_tsupport h, mul_zero, mul_zero]
      _ = 0 := by rw [hweak]; simp
  -- uniform bound on `D(x₀, R/4)` from the area mean value and `‖ψ ⋆ w‖₁ ≤ ‖w‖₁`
  set I := ∫⁻ x, ‖w x‖ₑ with hI
  have hIt : I ≠ ⊤ := hwi.2.ne
  have hbound : ∀ n, ∀ y ∈ ball x₀ (R / 4), ‖Fn n y‖ ≤ I.toReal / (Real.pi * (R / 4) ^ 2) := by
    intro n y hy
    have hsub : closedBall y (R / 4) ⊆ ball x₀ (R / 2) :=
      closedBall_subset_ball' (by have := mem_ball.1 hy; linarith)
    have h1 := ofReal_mul_norm_le_lintegral_ball (by positivity : 0 < R / 4) ((hhol n).mono hsub)
    have hψ1 : ∫⁻ x, ENNReal.ofReal ((b n).normed volume x) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (b n).integrable_normed
        (Eventually.of_forall fun x => (b n).nonneg_normed x), (b n).integral_normed,
        ENNReal.ofReal_one]
    have h2 : ∫⁻ z in ball y (R / 4), ENNReal.ofReal ‖Fn n z‖ ≤ I := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      simp_rw [ofReal_norm]
      exact lintegral_enorm_convolution_le (b n).nonneg_normed
        ((b n).contDiff_normed (n := 0)).continuous.measurable hψ1 hwm.measurable
    have h3 := h1.trans h2
    rw [ENNReal.ofReal_le_iff_le_toReal hIt] at h3
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- Montel and identification of the limit
  obtain ⟨φs, hφs, F, hFd, hFt⟩ := montel isOpen_ball
    (fun n => (hhol n).mono (ball_subset_ball (by linarith)))
    fun x hx => ⟨_, eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy n => hbound n y hy⟩
  refine ⟨F, hFd, ?_⟩
  have hae' : ∀ᵐ x ∂volume.restrict (ball x₀ (R / 4)),
      Tendsto (fun k => Fn (φs k) x) atTop (𝓝 (w x)) :=
    ae_restrict_of_ae (hae.mono fun x hx => hx.comp hφs.tendsto_atTop)
  filter_upwards [hae', ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hvw]
    with x hx hxB hxw
  rw [← tendsto_nhds_unique hx (hFt.tendsto_at hxB), ← hxw,
    indicator_of_mem (ball_subset_closedBall (ball_subset_ball (by linarith) hxB))]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
**Weyl's lemma for `∂̄`.** A locally integrable `u` with `∂u/∂z̄ = 0` weakly on an open set `Ω`
agrees almost everywhere on `Ω` with a function holomorphic on `Ω`. -/
theorem HasWeakDbar.exists_differentiableOn_ae_eq {Ω : Set ℂ} {u : ℂ → ℂ} (hΩ : IsOpen Ω)
    (hu : HasWeakDbar Ω u 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Ω ∧ u =ᵐ[volume.restrict Ω] F := by
  have hloc : ∀ z ∈ Ω, ∃ r > 0, ∃ G : ℂ → ℂ, ball z r ⊆ Ω ∧ DifferentiableOn ℂ G (ball z r) ∧
      u =ᵐ[volume.restrict (ball z r)] G := by
    intro z hz
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ z hz
    obtain ⟨G, hG, hGu⟩ := hu.exists_differentiableOn_ball_ae_eq (half_pos hR)
      ((closedBall_subset_ball (half_lt_self hR)).trans hRΩ)
    exact ⟨R / 2 / 4, by positivity, G, (ball_subset_ball (by linarith)).trans hRΩ, hG, hGu⟩
  choose! r hr G hGΩ hG hGu using hloc
  have hagree : ∀ z ∈ Ω, ∀ z' ∈ Ω, EqOn (G z) (G z') (ball z (r z) ∩ ball z' (r z')) := by
    intro z hz z' hz'
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_ball.inter isOpen_ball)
      ((hG z hz).continuousOn.mono inter_subset_left)
      ((hG z' hz').continuousOn.mono inter_subset_right)
    have h1 : u =ᵐ[volume.restrict (ball z (r z) ∩ ball z' (r z'))] G z :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hGu z hz)
    have h2 : u =ᵐ[volume.restrict (ball z (r z) ∩ ball z' (r z'))] G z' :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hGu z' hz')
    exact h1.symm.trans h2
  set F : ℂ → ℂ := fun y => G y y with hF
  have hFG : ∀ z ∈ Ω, EqOn F (G z) (ball z (r z)) := fun z hz y hy =>
    hagree y (hGΩ z hz hy) z hz ⟨mem_ball_self (hr y (hGΩ z hz hy)), hy⟩
  refine ⟨F, fun z hz => ?_, ?_⟩
  · have hn : ball z (r z) ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_self (hr z hz))
    exact (((hG z hz) z (mem_ball_self (hr z hz))).differentiableAt hn).congr_of_eventuallyEq
      (eventually_of_mem hn (hFG z hz)) |>.differentiableWithinAt
  · rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hΩ.measurableSet]
    refine measure_null_of_locally_null _ fun z hz => ⟨_, inter_mem_nhdsWithin _
      (isOpen_ball.mem_nhds (mem_ball_self (hr z hz.2))), ?_⟩
    have h0 := hGu z hz.2
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_ball] at h0
    refine measure_mono_null ?_ h0
    intro y hy
    refine ⟨fun h => hy.1.1 ?_, hy.2⟩
    rw [h, hFG z hz.2 hy.2]

end Complex
