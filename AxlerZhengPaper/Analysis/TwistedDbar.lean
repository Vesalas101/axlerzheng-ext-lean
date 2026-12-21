import AxlerZhengPaper.Analysis.DbarProjection
import AxlerZhengPaper.Analysis.WeakDbarLipschitz
import AxlerZhengPaper.Analysis.LipschitzProduct

/-!
# The `e^ψ`-twisted estimate for the minimal solution of ∂̄

Let `Ω ⊆ ℂ` be open, `Φ` real and `C²` on `Ω` with `λ = ΔΦ/4 > 0`, and let `u` solve `∂̄u = g`
weakly on `Ω`, with `u ∈ L²(Ω, e^{−Φ})` orthogonal to the square-integrable holomorphic
functions (the L²-minimal solution). For a bounded, locally Lipschitz real `ψ` with
`|ψ_z| ≤ √λ / 2` almost everywhere,
`‖e^ψ u‖ ≤ 2 ‖e^ψ g / √λ‖` in `L²(Ω, e^{−Φ})` (`Complex.integral_norm_sq_mul_exp_le`).

This inserts a distance weight into the weighted L² estimate. A direct argument would write
`u = D v` with `v` in the completion of the test space in `‖D v‖`. Here `u` is only known to be
in the closed range of `D` (`Complex.exists_dbarAdjoint_near`, from orthogonality and Weyl's
lemma), so the computation is done for a test function `v` with `D v` close to `u` and the error is sent to zero:

* with `w = e^ψ v`, `A = e^ψ D v = D w + ψ_z w` and `B = ψ_z w`, testing the equation with
  `b = e^{2ψ} v` gives `⟨A − 2B, e^ψ u⟩ = ⟨√λ w, e^ψ g/√λ⟩`;
* the coercive inequality for `w` gives `‖√λ w‖ ≤ ‖D w‖`, and `|ψ_z| ≤ √λ/2` gives
  `‖B‖ ≤ ‖√λ w‖ / 2`;
* `Complex.norm_le_of_twisted` turns these into `‖e^ψ u‖ ≤ 2 ‖e^ψ g/√λ‖ + 4 ‖e^ψ u − A‖`.

Lean's inner product is conjugate-linear in the first slot; the integrals are written out, so a
first-linear convention would only reorder factors.
-/

open MeasureTheory Set Filter Metric ComplexConjugate InnerProductSpace Laplacian
open scoped InnerProductSpace ContDiff NNReal Topology

namespace Complex

variable {Ω : Set ℂ} {Φ : ℂ → ℝ}

/-! ### Hilbert-space step -/

/-- PAPER: Main Axler Zheng.tex:81-100 (inserting a distance weight)
The algebra of the twisted estimate. With `A = W + B`, `‖B‖ ≤ ‖S‖/2`, `‖S‖ ≤ ‖W‖` and
`⟪A − 2B, U⟫ = ⟪S, G⟫`, one has `‖U‖ ≤ 2‖G‖ + 4‖U − A‖`. -/
theorem norm_le_of_twisted {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B W S G U : H} (hA : A = W + B) (hB : ‖B‖ ≤ ‖S‖ / 2) (hS : ‖S‖ ≤ ‖W‖)
    (heq : ⟪A - (2 : ℂ) • B, U⟫_ℂ = ⟪S, G⟫_ℂ) : ‖U‖ ≤ 2 * ‖G‖ + 4 * ‖U - A‖ := by
  subst hA
  set X := ‖W‖
  set η := ‖U - (W + B)‖
  have hBX : ‖B‖ ≤ X / 2 := hB.trans (by linarith)
  have hX0 : 0 ≤ X := norm_nonneg _
  have hη0 : 0 ≤ η := norm_nonneg _
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg _
  have hG0 : 0 ≤ ‖G‖ := norm_nonneg _
  have e1 : W + B - (2 : ℂ) • B = W - B := by rw [two_smul]; abel
  rw [e1] at heq
  have hre : RCLike.re ⟪W - B, W + B⟫_ℂ = X ^ 2 - ‖B‖ ^ 2 := by
    simp only [inner_sub_left, inner_add_right, map_sub, map_add, inner_self_eq_norm_sq]
    rw [inner_re_symm (𝕜 := ℂ) B W]; ring
  have hsplit : ⟪W - B, W + B⟫_ℂ = ⟪S, G⟫_ℂ - ⟪W - B, U - (W + B)⟫_ℂ := by
    rw [inner_sub_right, heq]; ring
  have hWB : ‖W - B‖ ≤ X + ‖B‖ := norm_sub_le _ _
  have h1 : X ^ 2 - ‖B‖ ^ 2 ≤ ‖S‖ * ‖G‖ + (X + ‖B‖) * η := by
    rw [← hre, hsplit, map_sub]
    have a1 := (RCLike.re_le_norm ⟪S, G⟫_ℂ).trans (norm_inner_le_norm S G)
    have a2 : -RCLike.re ⟪W - B, U - (W + B)⟫_ℂ ≤ (X + ‖B‖) * η :=
      (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hWB hη0)))
    linarith
  have h2 : ‖S‖ * ‖G‖ ≤ X * ‖G‖ := mul_le_mul_of_nonneg_right hS hG0
  have h3 : ‖B‖ ^ 2 ≤ X ^ 2 / 4 := by nlinarith
  have h4 : (X + ‖B‖) * η ≤ 3 / 2 * X * η := by nlinarith
  have hX : X ≤ 4 / 3 * ‖G‖ + 2 * η := by nlinarith
  have hU : ‖U‖ ≤ ‖W + B‖ + η := norm_le_insert' U (W + B)
  have hWB' : ‖W + B‖ ≤ X + ‖B‖ := norm_add_le _ _
  linarith

/-! ### Pointwise calculus -/

/-- PAPER: Main Axler Zheng.tex:81-100
`D(e^θ v) = e^θ (D v − θ_z v)` at a point where `θ` and `v` are differentiable. -/
theorem dbarAdjoint_cexp_mul {θ : ℂ → ℝ} {v : ℂ → ℂ} {z : ℂ} (hθ : DifferentiableAt ℝ θ z)
    (hv : DifferentiableAt ℝ v z) :
    dbarAdjoint Φ (fun w => cexp (θ w) * v w) z =
      cexp (θ z) * (dbarAdjoint Φ v z - dz (fun w => (θ w : ℂ)) z * v z) := by
  have hθc : DifferentiableAt ℝ (fun w => (θ w : ℂ)) z := ofRealCLM.differentiableAt.comp z hθ
  simp only [dbarAdjoint]
  rw [dz_mul hθc.cexp hv, dz_cexp hθc]; ring

/-- PAPER: Main Axler Zheng.tex:81-100
`∂̄(conj(b) e^{−Φ}) = −conj(D b) e^{−Φ}` at a point where `Φ` and `b` are differentiable. -/
theorem dzbar_conj_mul_cexp_neg_of_differentiableAt {b : ℂ → ℂ} {z : ℂ}
    (hΦ : DifferentiableAt ℝ Φ z) (hb : DifferentiableAt ℝ b z) :
    dzbar (fun w => conj (b w) * cexp (-(Φ w : ℂ))) z =
      -(conj (dbarAdjoint Φ b z) * cexp (-(Φ z : ℂ))) := by
  have hΦd : DifferentiableAt ℝ (fun w => (Φ w : ℂ)) z := ofRealCLM.differentiableAt.comp z hΦ
  have hcd : DifferentiableAt ℝ (fun w => conj (b w)) z := (conjCLE.differentiable (b z)).comp z hb
  have hnd : DifferentiableAt ℝ (fun w => -(Φ w : ℂ)) z := hΦd.neg
  rw [dzbar_mul hcd hnd.cexp, dzbar_conj, dzbar_cexp hnd, dzbar_neg, dzbar_ofReal]
  simp only [dbarAdjoint, map_add, map_neg, map_mul]
  ring

/-- PAPER: Main Axler Zheng.tex:81-100 -/
theorem dz_ofReal_two_mul {ψ : ℂ → ℝ} {z : ℂ} (hψ : DifferentiableAt ℝ ψ z) :
    dz (fun w => ((2 * ψ w : ℝ) : ℂ)) z = 2 * dz (fun w => (ψ w : ℂ)) z := by
  have hψc : DifferentiableAt ℝ (fun w => (ψ w : ℂ)) z := ofRealCLM.differentiableAt.comp z hψ
  have h := hψc.hasFDerivAt.const_mul (2 : ℂ)
  have e : (fun w => ((2 * ψ w : ℝ) : ℂ)) = fun w => 2 * (ψ w : ℂ) := by funext w; push_cast; ring
  rw [e, dz_eq_of_hasFDerivAt h, dz]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- PAPER: Main Axler Zheng.tex:81-100 -/
theorem measurable_dz (f : ℂ → ℂ) : Measurable (dz f) := by
  have h1 := measurable_fderiv_apply_const ℝ f (1 : ℂ)
  have hI := measurable_fderiv_apply_const ℝ f I
  show Measurable fun z => (1 / 2 : ℂ) • (fderiv ℝ f z 1 - I • fderiv ℝ f z I)
  exact (h1.sub (hI.const_smul I)).const_smul (1 / 2 : ℂ)

/-! ### Locally Lipschitz weights -/

/-- PAPER: Main Axler Zheng.tex:81-100 -/
theorem _root_.LocallyLipschitzOn.comp_contDiff {ψ : ℂ → ℝ} (hψ : LocallyLipschitzOn Ω ψ) {F : ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) : LocallyLipschitzOn Ω fun z => F (ψ z) := by
  rw [locallyLipschitzOn_iff_restrict] at hψ ⊢
  exact hF.locallyLipschitz.comp hψ

/-- PAPER: Main Axler Zheng.tex:81-100
A `C¹` function on an open set is locally Lipschitz there. -/
theorem _root_.ContDiffOn.locallyLipschitzOn_of_isOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s) : LocallyLipschitzOn s f := by
  intro x hx
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hs x hx
  obtain ⟨K, t, ht, hl⟩ := (hf.mono hb).locallyLipschitzOn (convex_ball x r) (mem_ball_self hr)
  refine ⟨K, t, nhdsWithin_le_nhds ?_, hl⟩
  rwa [nhdsWithin_eq_nhds.2 (ball_mem_nhds x hr)] at ht

/-- PAPER: Main Axler Zheng.tex:81-100
Rademacher on a compact subset of the open set where `ψ` is locally Lipschitz. -/
theorem _root_.LocallyLipschitzOn.ae_differentiableAt_of_isCompact (hΩ : IsOpen Ω) {ψ : ℂ → ℝ}
    (hψ : LocallyLipschitzOn Ω ψ) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∀ᵐ z, z ∈ K → DifferentiableAt ℝ ψ z := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨C, hC⟩ := (hψ.mono hδΩ).exists_lipschitzOnWith_of_compact hK.cthickening
  have hU : LipschitzOnWith C ψ (thickening δ K) := hC.mono (thickening_subset_cthickening δ K)
  filter_upwards [hU.ae_differentiableWithinAt_of_mem (μ := volume)] with z hz hzK
  have hzU : z ∈ thickening δ K := self_subset_thickening hδ K hzK
  exact (hz hzU).differentiableAt (isOpen_thickening.mem_nhds hzU)

/-! ### Square integrability -/

/-- PAPER: Main Axler Zheng.tex:81-100
A bounded function vanishing off a compact subset of `Ω` is in `L²(Ω, e^{−Φ})`. -/
theorem memLp_weighted_of_bound (hΩ : IsOpen Ω) (hΦ : ContinuousOn Φ Ω) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (h0 : ∀ z ∉ K, f z = 0) :
    MemLp f 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)) := by
  have hm := hΩ.measurableSet
  have hwc : ContinuousOn (fun z => Real.exp (-Φ z)) Ω :=
    Real.continuous_exp.comp_continuousOn hΦ.neg
  rw [memLp_two_weightedMeasure_iff hm (hwc.aemeasurable hm) (fun z _ => Real.exp_pos _) hf]
  obtain ⟨Le, hLe⟩ := hK.exists_bound_of_continuousOn (hwc.mono hKΩ)
  have hKi : IntegrableOn (fun z => Real.exp (-Φ z) * ‖f z‖ ^ 2) K :=
    (integrableOn_const hK.measure_lt_top.ne (C := Le * B ^ 2)).mono'
      (((hwc.mono hKΩ).aestronglyMeasurable hK.measurableSet).mul
        ((hf.mono_measure (Measure.restrict_mono hKΩ le_rfl)).norm.pow 2))
      ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun z hz => by
        have h1 := hLe z hz
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hB z) 2
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul h1 h2 (by positivity) ((Real.exp_pos _).le.trans h1)))
  exact hKi.of_forall_sdiff_eq_zero hm fun z hz => by simp [h0 z hz.2]

/-! ### The closed range of `D` -/

/-- PAPER: Main Axler Zheng.tex:81-100 (the unique minimal solution)
A function in `L²(Ω, e^{−Φ})` orthogonal to the square-integrable holomorphic functions lies in
the closure of `{D v : v test function}`: if `f ⊥ D v` for all `v` then `∂̄f = 0` weakly, so `f`
is holomorphic by Weyl's lemma. -/
theorem exists_dbarAdjoint_near (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω) {u : ℂ → ℂ}
    (huL : MemLp u 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)))
    (horth : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h Ω →
      IntegrableOn (fun z => ‖h z‖ ^ 2 * Real.exp (-Φ z)) Ω →
        ∫ z in Ω, u z * conj (h z) * Real.exp (-Φ z) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : dbarTestSpace Ω,
      ‖huL.toLp u - linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ) v‖ < ε := by
  have hm := hΩ.measurableSet
  have hΦc := hΦ.continuousOn
  have hwc : ContinuousOn (fun z => Real.exp (-Φ z)) Ω :=
    Real.continuous_exp.comp_continuousOn hΦc.neg
  have hwm : AEMeasurable (fun z => Real.exp (-Φ z)) (volume.restrict Ω) := hwc.aemeasurable hm
  have hwp : ∀ z ∈ Ω, 0 < Real.exp (-Φ z) := fun z _ => Real.exp_pos _
  have hac := absolutelyContinuous_weightedMeasure hm hwm hwp
  set Dl := linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ)
  set T := LinearMap.range Dl
  have hmem : huL.toLp u ∈ T.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro f hf
    have hf' : ∀ v, ⟪Dl v, f⟫_ℂ = 0 := fun v =>
      (Submodule.mem_orthogonal _ _).1 hf _ (LinearMap.mem_range_self _ v)
    have hfm : AEStronglyMeasurable (f : ℂ → ℂ) (volume.restrict Ω) :=
      (Lp.aestronglyMeasurable f).mono_ac hac
    have hfi : IntegrableOn (fun z => Real.exp (-Φ z) * ‖f z‖ ^ 2) Ω :=
      (memLp_two_weightedMeasure_iff hm hwm hwp hfm).1 (Lp.memLp f)
    have hvar : ∀ v : dbarTestSpace Ω,
        ∫ z in Ω, f z * conj (dbarAdjoint Φ v z) * (Real.exp (-Φ z) : ℂ) =
          ∫ z in Ω, (0 : ℂ → ℂ) z * conj ((v : ℂ → ℂ) z) * (Real.exp (-Φ z) : ℂ) := by
      intro v
      have h := hf' v
      rw [inner_weightedMeasure hm hwm hwp] at h
      simp only [Pi.zero_apply, zero_mul, integral_zero]
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [ae_toLp_weighted hΩ hΦc (memLp_dbarAdjointLinear hΩ hΦ v)] with z hz
      simp only [Dl]
      rw [linearToLp_apply, hz]
      simp only [dbarAdjointLinear, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply',
        real_smul]
      ring
    have hweak : HasWeakDbar Ω f 0 :=
      ⟨locallyIntegrableOn_of_integrableOn_mul_sq hΩ hfm hwc hwp hfi,
        locallyIntegrable_zero.locallyIntegrableOn _, fun φ hφ hφc hφΩ => by
          simpa using integral_mul_dzbar_eq_of_variational hΩ hΦ hvar φ hφ hφc hφΩ⟩
    obtain ⟨h, hh, hae⟩ := hweak.exists_differentiableOn_ae_eq hΩ
    have hhi : IntegrableOn (fun z => ‖h z‖ ^ 2 * Real.exp (-Φ z)) Ω := by
      refine hfi.congr_fun_ae ?_
      filter_upwards [hae] with z hz
      rw [hz, mul_comm]
    have h0 := horth h hh hhi
    rw [inner_weightedMeasure hm hwm hwp]
    calc ∫ z in Ω, Real.exp (-Φ z) • ⟪f z, (huL.toLp u : Lp ℂ 2 _) z⟫_ℂ
        = ∫ z in Ω, u z * conj (h z) * Real.exp (-Φ z) := by
          refine integral_congr_ae ?_
          filter_upwards [hac.ae_le huL.coeFn_toLp, hae] with z h1 h2
          rw [h1, h2]
          simp only [RCLike.inner_apply', real_smul]
          ring
      _ = 0 := h0
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
  obtain ⟨b, ⟨v, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 hmem ε hε
  exact ⟨v, by rwa [dist_eq_norm] at hb⟩

/-! ### The estimate for one test function -/

/-- PAPER: Main Axler Zheng.tex:81-100 (inserting a distance weight)
The computation for one test function `v`, with the error `‖u − D v‖`:
`‖e^ψ u‖ ≤ 2 ‖e^ψ g/√λ‖ + 4 e^M ‖u − D v‖` in `L²(Ω, e^{−Φ})`. -/
theorem norm_exp_mul_le_of_test (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω)
    (hlam : ∀ z ∈ Ω, 0 < Δ Φ z) {u g : ℂ → ℂ} (hu : HasWeakDbar Ω u g)
    (huL : MemLp u 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)))
    {ψ : ℂ → ℝ} (hψ : LocallyLipschitzOn Ω ψ) {M : ℝ} (hψM : ∀ z ∈ Ω, ψ z ≤ M)
    (hψz : ∀ᵐ z ∂volume.restrict Ω,
      ‖dz (fun w => (ψ w : ℂ)) z‖ ≤ Real.sqrt (Δ Φ z / 4) / 2)
    (hUL : MemLp (fun z => cexp (ψ z) * u z) 2
      (weightedMeasure volume Ω fun z => Real.exp (-Φ z)))
    (hGL : MemLp (fun z => cexp (ψ z) * g z / (Real.sqrt (Δ Φ z / 4) : ℂ)) 2
      (weightedMeasure volume Ω fun z => Real.exp (-Φ z)))
    (v : dbarTestSpace Ω) :
    ‖hUL.toLp _‖ ≤ 2 * ‖hGL.toLp _‖ +
      4 * (Real.exp M * ‖huL.toLp u - linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ) v‖) := by
  set μ := weightedMeasure volume Ω fun z => Real.exp (-Φ z) with hμ
  have hm := hΩ.measurableSet
  have hΦc := hΦ.continuousOn
  have hwc : ContinuousOn (fun z => Real.exp (-Φ z)) Ω :=
    Real.continuous_exp.comp_continuousOn hΦc.neg
  have hwm : AEMeasurable (fun z => Real.exp (-Φ z)) (volume.restrict Ω) := hwc.aemeasurable hm
  have hwp : ∀ z ∈ Ω, 0 < Real.exp (-Φ z) := fun z _ => Real.exp_pos _
  have hμac : μ ≪ volume.restrict Ω := weightedMeasure_absolutelyContinuous
  have hac : volume.restrict Ω ≪ μ := absolutelyContinuous_weightedMeasure hm hwm hwp
  have hΩae : ∀ᵐ z ∂μ, z ∈ Ω := hμac.ae_le (ae_restrict_mem hm)
  have hLc := continuousOn_laplacian_div_four hΩ hΦ
  have hLp : ∀ z ∈ Ω, 0 < Δ Φ z / 4 := fun z hz => by have := hlam z hz; positivity
  have hΦ1 : ContDiffOn ℝ 1 Φ Ω := hΦ.of_le one_le_two
  have hΦd : ∀ z ∈ Ω, DifferentiableAt ℝ Φ z := fun z hz =>
    (hΦ1.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz)
  have hΦc' : ContDiffOn ℝ (1 + 1) (fun w => (Φ w : ℂ)) Ω :=
    (show (2 : WithTop ℕ∞) = 1 + 1 by norm_num) ▸ ofRealCLM.contDiff.comp_contDiffOn hΦ
  have hΦz : ContinuousOn (dz fun w => (Φ w : ℂ)) Ω := (hΦc'.dz hΩ).continuousOn
  have hEc : ContinuousOn (fun z => cexp (ψ z)) Ω :=
    continuous_exp.comp_continuousOn (continuous_ofReal.comp_continuousOn hψ.continuousOn)
  have hE : ∀ z ∈ Ω, ‖cexp (ψ z)‖ ≤ Real.exp M := fun z hz => by
    rw [norm_exp_ofReal]; exact Real.exp_le_exp.2 (hψM z hz)
  have hsqc : ContinuousOn (fun z => (Real.sqrt (Δ Φ z / 4) : ℂ)) Ω :=
    continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hLc)
  -- the test function
  obtain ⟨hv2, hvc, hvΩ⟩ := v.2
  set V : ℂ → ℂ := (v : ℂ → ℂ) with hV
  set K := tsupport V
  have hK : IsCompact K := hvc.isCompact
  have hvz : ∀ z ∉ K, V z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hDVz : ∀ z ∉ K, dbarAdjoint Φ V z = 0 := fun z hz =>
    dbarAdjoint_eq_zero_of_notMem_tsupport hz
  have hVd : ∀ z, DifferentiableAt ℝ V z := fun z => hv2.differentiable two_ne_zero z
  obtain ⟨CV, hVlip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hvc hv2 two_ne_zero
  have hψd := hψ.ae_differentiableAt_of_isCompact hΩ hK hvΩ
  obtain ⟨BV, hBV⟩ := hv2.continuous.bounded_above_of_compact_support hvc
  have bnd : ∀ {f : ℂ → ℂ} {c : ℝ}, (∀ z ∈ K, ‖f z‖ ≤ c) → (∀ z ∉ K, f z = 0) →
      ∀ z, ‖f z‖ ≤ max c 0 := fun h1 h0 z => by
    by_cases hz : z ∈ K
    · exact (h1 z hz).trans (le_max_left _ _)
    · rw [h0 z hz, norm_zero]; exact le_max_right _ _
  -- `w = e^ψ v`
  set W : ℂ → ℂ := fun z => cexp (ψ z) * V z with hW
  have hWz : ∀ z ∉ K, W z = 0 := fun z hz => by simp [hW, hvz z hz]
  have hWK : tsupport W ⊆ K := tsupport_mul_subset_right
  have hWb : ∀ z ∈ K, ‖W z‖ ≤ Real.exp M * BV := fun z hz => by
    rw [norm_mul]; exact mul_le_mul (hE z (hvΩ hz)) (hBV z) (norm_nonneg _) (Real.exp_pos _).le
  have hEloc : LocallyLipschitzOn Ω fun z => cexp (ψ z) :=
    hψ.comp_contDiff (F := fun r : ℝ => cexp r) ((Complex.contDiff_exp (𝕜 := ℝ)).comp ofRealCLM.contDiff)
  obtain ⟨CW, hWlip⟩ := hEloc.lipschitzWith_mul hΩ hVlip hvc hvΩ
  have hWc : Continuous W := hWlip.continuous
  have hWcs : HasCompactSupport W := IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hWK
  set ψz : ℂ → ℂ := dz fun w => (ψ w : ℂ) with hψz'
  have hDW : ∀ᵐ z, dbarAdjoint Φ W z =
      cexp (ψ z) * (dbarAdjoint Φ V z - ψz z * V z) := by
    filter_upwards [hψd] with z hz
    by_cases hzK : z ∈ K
    · exact dbarAdjoint_cexp_mul (hz hzK) (hVd z)
    · rw [dbarAdjoint_eq_zero_of_notMem_tsupport (fun h => hzK (hWK h)), hDVz z hzK, hvz z hzK]
      ring
  -- the square-integrable functions
  set Sf : ℂ → ℂ := fun z => (Real.sqrt (Δ Φ z / 4) : ℂ) * W z with hSf
  set Bf : ℂ → ℂ := fun z => ψz z * W z with hBf
  set Af : ℂ → ℂ := fun z => cexp (ψ z) * dbarAdjoint Φ V z with hAf
  obtain ⟨Ll, hLl⟩ := hK.exists_bound_of_continuousOn (hsqc.mono hvΩ)
  obtain ⟨LΦ, hLΦ⟩ := hK.exists_bound_of_continuousOn (hΦz.mono hvΩ)
  have hSL : MemLp Sf 2 μ := memLp_weighted_of_bound hΩ hΦc
    ((hsqc.mul hWc.continuousOn).aestronglyMeasurable hm)
    (bnd (fun z hz => by
      rw [norm_mul]
      exact mul_le_mul (hLl z hz) (hWb z hz) (norm_nonneg _) ((norm_nonneg _).trans (hLl z hz)))
      (fun z hz => by simp [hSf, hWz z hz])) hK hvΩ (fun z hz => by simp [hSf, hWz z hz])
  have hDWform : dbarAdjoint Φ W = fun z => -dz W z + dz (fun w => (Φ w : ℂ)) z * W z := rfl
  have hDWL : MemLp (dbarAdjoint Φ W) 2 μ := by
    refine memLp_weighted_of_bound hΩ hΦc ?_ (bnd (c := CW + LΦ * (Real.exp M * BV))
      (fun z hz => ?_) (fun z hz => dbarAdjoint_eq_zero_of_notMem_tsupport fun h => hz (hWK h)))
      hK hvΩ (fun z hz => dbarAdjoint_eq_zero_of_notMem_tsupport fun h => hz (hWK h))
    · rw [hDWform]
      exact (measurable_dz W).aestronglyMeasurable.neg.add
        ((hΦz.aestronglyMeasurable hm).mul hWc.aestronglyMeasurable)
    · rw [hDWform]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg]; exact (norm_dz_le _ _).trans (norm_fderiv_le_of_lipschitz ℝ hWlip)
      · rw [norm_mul]
        exact mul_le_mul (hLΦ z hz) (hWb z hz) (norm_nonneg _) ((norm_nonneg _).trans (hLΦ z hz))
  have hBL : MemLp Bf 2 μ := by
    refine (hSL.const_smul (1 / 2 : ℂ)).of_le
      ((measurable_dz _).mul hWc.measurable).aestronglyMeasurable ?_
    filter_upwards [hμac.ae_le hψz] with z hz
    simp only [hBf, hSf, Pi.smul_apply, smul_eq_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have := mul_le_mul_of_nonneg_right hz (norm_nonneg (W z))
    linarith
  have hDVL : MemLp (dbarAdjoint Φ V) 2 μ := memLp_dbarAdjointLinear hΩ hΦ v
  have hAL : MemLp Af 2 μ := by
    refine (hDVL.const_smul (Real.exp M : ℂ)).of_le
      (((hEc.aestronglyMeasurable hm).mono_ac hμac).mul hDVL.aestronglyMeasurable) ?_
    filter_upwards [hΩae] with z hz
    simp only [hAf, Pi.smul_apply, smul_eq_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos M).le]
    exact mul_le_mul_of_nonneg_right (hE z hz) (norm_nonneg _)
  -- (i) `A = D w + B`
  have hAeq : hAL.toLp Af = hDWL.toLp _ + hBL.toLp Bf := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [hμac.ae_le (ae_restrict_of_ae hDW)] with z hz
    rw [Pi.add_apply, hz]
    simp only [hAf, hBf, hW]; ring
  -- (ii) `‖B‖ ≤ ‖√λ w‖ / 2`
  have hBS : ‖hBL.toLp Bf‖ ≤ ‖hSL.toLp Sf‖ / 2 := by
    have h := Lp.norm_le_norm_of_ae_le (f := hBL.toLp Bf) (g := (1 / 2 : ℂ) • hSL.toLp Sf) ?_
    · rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h; linarith
    filter_upwards [hBL.coeFn_toLp, Lp.coeFn_smul (1 / 2 : ℂ) (hSL.toLp Sf), hSL.coeFn_toLp,
      hμac.ae_le hψz] with z h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3]
    simp only [hBf, hSf, smul_eq_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have := mul_le_mul_of_nonneg_right h4 (norm_nonneg (W z))
    linarith
  -- (iii) `‖√λ w‖ ≤ ‖D w‖`
  have hSD : ‖hSL.toLp Sf‖ ≤ ‖hDWL.toLp _‖ := by
    have hcoer : ∫ z, Δ Φ z / 4 * ‖W z‖ ^ 2 * Real.exp (-Φ z) ≤
        ∫ z, ‖dbarAdjoint Φ W z‖ ^ 2 * Real.exp (-Φ z) :=
      integral_laplacian_mul_norm_sq_le_of_lipschitz hΩ hΦ hWlip hWcs (hWK.trans hvΩ)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_weightedMeasure (𝕜 := ℂ) hm hwm hwp, norm_sq_weightedMeasure (𝕜 := ℂ) hm hwm hwp]
    have hout : ∀ z ∉ Ω, z ∉ tsupport W := fun z hz h => hz (hvΩ (hWK h))
    convert hcoer using 1
    · refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (hout z hz)]; simp)
      refine integral_congr_ae ?_
      filter_upwards [hac.ae_le hSL.coeFn_toLp, ae_restrict_mem hm] with z h1 hzΩ
      rw [h1]
      simp only [hSf, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hLp z hzΩ).le]
      ring
    · refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun z hz => by
        rw [dbarAdjoint_eq_zero_of_notMem_tsupport (hout z hz)]; simp)
      refine integral_congr_ae ?_
      filter_upwards [hac.ae_le hDWL.coeFn_toLp] with z h1
      rw [h1]; ring
  -- (iv) testing the equation with `b = e^{2ψ} v`
  set E2 : ℂ → ℂ := fun z => cexp (((2 * ψ z : ℝ)) : ℂ) with hE2
  set b : ℂ → ℂ := fun z => E2 z * V z with hb
  set φ : ℂ → ℂ := fun z => cexp (-(Φ z : ℂ)) * (E2 z * conj (V z)) with hφ
  have hE2loc : LocallyLipschitzOn Ω E2 :=
    hψ.comp_contDiff (F := fun r : ℝ => cexp ((2 * r : ℝ) : ℂ))
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))
  obtain ⟨Cc, hcV⟩ : ∃ C, LipschitzWith C fun z => conj (V z) :=
    ⟨_, conjLIE.lipschitzWith.comp hVlip⟩
  have hcVc : HasCompactSupport fun z => conj (V z) := hvc.comp_left (map_zero _)
  have hcVK : tsupport (fun z => conj (V z)) ⊆ K := tsupport_comp_subset (map_zero _) V
  obtain ⟨C1, h1lip⟩ := hE2loc.lipschitzWith_mul hΩ hcV hcVc (hcVK.trans hvΩ)
  have h1K : tsupport (fun z => E2 z * conj (V z)) ⊆ K := tsupport_mul_subset_right.trans hcVK
  have h1c : HasCompactSupport fun z => E2 z * conj (V z) :=
    IsCompact.of_isClosed_subset hK (isClosed_tsupport _) h1K
  have hEΦ : LocallyLipschitzOn Ω fun z => cexp (-(Φ z : ℂ)) :=
    ContDiffOn.locallyLipschitzOn_of_isOpen hΩ (ofRealCLM.contDiff.comp_contDiffOn hΦ1).neg.cexp
  obtain ⟨Cφ, hφlip⟩ := hEΦ.lipschitzWith_mul hΩ h1lip h1c (h1K.trans hvΩ)
  have hφK : tsupport φ ⊆ K := tsupport_mul_subset_right.trans h1K
  have hφc : HasCompactSupport φ := IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hφK
  have hweak := hu.integral_mul_dzbar_of_lipschitz hΩ hφlip hφc (hφK.trans hvΩ)
  have hφform : φ = fun w => conj (b w) * cexp (-(Φ w : ℂ)) := by
    funext w; simp only [hφ, hb, hE2, map_mul, ← exp_conj, conj_ofReal]; ring
  have hdφ : ∀ᵐ z, z ∈ Ω → dzbar φ z =
      -(conj (E2 z * (dbarAdjoint Φ V z - 2 * ψz z * V z)) * cexp (-(Φ z : ℂ))) := by
    filter_upwards [hψd] with z hz hzΩ
    by_cases hzK : z ∈ K
    · have hψdz := hz hzK
      have hθ : DifferentiableAt ℝ (fun w => 2 * ψ w) z := hψdz.const_mul 2
      have hbd : DifferentiableAt ℝ b z :=
        ((ofRealCLM.differentiableAt.comp z hθ).cexp).mul (hVd z)
      rw [hφform, dzbar_conj_mul_cexp_neg_of_differentiableAt (hΦd z hzΩ) hbd]
      have := dbarAdjoint_cexp_mul (Φ := Φ) hθ (hVd z)
      rw [dz_ofReal_two_mul hψdz] at this
      simp only [hb, hE2]
      rw [this]
    · rw [dzbar_eq_zero_of_notMem_tsupport (fun h => hzK (hφK h)), hDVz z hzK, hvz z hzK]
      simp
  have hcw : ∀ z, ((Real.exp (-Φ z) : ℝ) : ℂ) = cexp (-(Φ z : ℂ)) := fun z => by
    rw [ofReal_exp, ofReal_neg]
  have hE2sq : ∀ z, E2 z = cexp (ψ z) * cexp (ψ z) := fun z => by
    simp only [hE2]; push_cast; rw [two_mul, Complex.exp_add]
  have hcexp : ∀ r : ℝ, conj (cexp (r : ℂ)) = cexp r := fun r => by rw [← exp_conj, conj_ofReal]
  have heq : ⟪hAL.toLp Af - (2 : ℂ) • hBL.toLp Bf, hUL.toLp _⟫_ℂ =
      ⟪hSL.toLp Sf, hGL.toLp _⟫_ℂ := by
    rw [inner_weightedMeasure hm hwm hwp, inner_weightedMeasure hm hwm hwp]
    have hL : ∫ z in Ω, Real.exp (-Φ z) • ⟪(hAL.toLp Af - (2 : ℂ) • hBL.toLp Bf : Lp ℂ 2 μ) z,
          (hUL.toLp _ : Lp ℂ 2 μ) z⟫_ℂ = ∫ z in Ω, -(u z * dzbar φ z) := by
      refine integral_congr_ae ?_
      filter_upwards [hac.ae_le (Lp.coeFn_sub (hAL.toLp Af) ((2 : ℂ) • hBL.toLp Bf)),
        hac.ae_le (Lp.coeFn_smul (2 : ℂ) (hBL.toLp Bf)), hac.ae_le hAL.coeFn_toLp,
        hac.ae_le hBL.coeFn_toLp, hac.ae_le hUL.coeFn_toLp, ae_restrict_of_ae hdφ,
        ae_restrict_mem hm] with z h1 h2 h3 h4 h5 h6 hzΩ
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, h5, h6 hzΩ, hE2sq]
      simp only [RCLike.inner_apply', real_smul, smul_eq_mul, hAf, hBf, hW, map_mul, map_sub,
        map_ofNat, hcexp, hcw]
      ring
    have hR : ∫ z in Ω, Real.exp (-Φ z) • ⟪(hSL.toLp Sf : Lp ℂ 2 μ) z,
          (hGL.toLp _ : Lp ℂ 2 μ) z⟫_ℂ = ∫ z in Ω, g z * φ z := by
      refine integral_congr_ae ?_
      filter_upwards [hac.ae_le hSL.coeFn_toLp, hac.ae_le hGL.coeFn_toLp, ae_restrict_mem hm]
        with z h1 h2 hzΩ
      rw [h1, h2]
      have hs : (Real.sqrt (Δ Φ z / 4) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (Real.sqrt_pos.2 (hLp z hzΩ)).ne'
      simp only [RCLike.inner_apply', real_smul, hSf, hW, hφ, hE2sq, map_mul, hcexp, hcw,
        conj_ofReal]
      field_simp
    have hφout : ∀ z ∉ Ω, z ∉ tsupport φ := fun z hz h => hz (hvΩ (hφK h))
    rw [hL, hR, integral_neg,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun z hz => by
        rw [dzbar_eq_zero_of_notMem_tsupport (hφout z hz), mul_zero],
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (hφout z hz), mul_zero],
      hweak, neg_neg]
  -- (v) `‖e^ψ u − A‖ ≤ e^M ‖u − D v‖`
  have hUA : ‖hUL.toLp _ - hAL.toLp Af‖ ≤
      Real.exp M * ‖huL.toLp u - linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ) v‖ := by
    rw [linearToLp_apply]
    have h := Lp.norm_le_norm_of_ae_le (f := hUL.toLp _ - hAL.toLp Af)
      (g := (Real.exp M : ℂ) • (huL.toLp u - hDVL.toLp _)) ?_
    · rwa [norm_smul, norm_real, Real.norm_of_nonneg (Real.exp_pos M).le] at h
    filter_upwards [Lp.coeFn_sub (hUL.toLp _) (hAL.toLp Af),
      Lp.coeFn_smul (Real.exp M : ℂ) (huL.toLp u - hDVL.toLp _),
      Lp.coeFn_sub (huL.toLp u) (hDVL.toLp _), hUL.coeFn_toLp, hAL.coeFn_toLp, huL.coeFn_toLp,
      hDVL.coeFn_toLp, hΩae] with z h1 h2 h3 h4 h5 h6 h7 hzΩ
    rw [h1, Pi.sub_apply, h4, h5, h2, Pi.smul_apply, h3, Pi.sub_apply, h6, h7]
    simp only [hAf, smul_eq_mul, ← mul_sub, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos M).le]
    exact mul_le_mul_of_nonneg_right (hE z hzΩ) (norm_nonneg _)
  have key := norm_le_of_twisted hAeq hBS hSD heq
  linarith

/-! ### The twisted estimate -/

/-- PAPER: Main Axler Zheng.tex:81-100 (inserting a distance weight)
**The `e^ψ`-twisted estimate.** Let `Φ` be real and `C²` on the open set `Ω` with
`λ = ΔΦ/4 > 0`, and let `u ∈ L²(Ω, e^{−Φ})` solve `∂̄u = g` weakly on `Ω` and be orthogonal to the
square-integrable holomorphic functions. For `ψ` real, bounded and locally Lipschitz on `Ω` with
`|ψ_z| ≤ √λ / 2` almost everywhere,
`∫_Ω |u|² e^{2ψ − Φ} ≤ 4 ∫_Ω |g|²/λ e^{2ψ − Φ}`, that is, `‖e^ψ u‖ ≤ 2 ‖e^ψ g/√λ‖`. -/
theorem integral_norm_sq_mul_exp_le (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω)
    (hlam : ∀ z ∈ Ω, 0 < Δ Φ z) {u g : ℂ → ℂ} (hu : HasWeakDbar Ω u g)
    (hui : IntegrableOn (fun z => ‖u z‖ ^ 2 * Real.exp (-Φ z)) Ω)
    (horth : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h Ω →
      IntegrableOn (fun z => ‖h z‖ ^ 2 * Real.exp (-Φ z)) Ω →
        ∫ z in Ω, u z * conj (h z) * Real.exp (-Φ z) = 0)
    (hg : IntegrableOn (fun z => ‖g z‖ ^ 2 / (Δ Φ z / 4) * Real.exp (-Φ z)) Ω)
    {ψ : ℂ → ℝ} (hψ : LocallyLipschitzOn Ω ψ) {M : ℝ} (hψM : ∀ z ∈ Ω, |ψ z| ≤ M)
    (hψz : ∀ᵐ z ∂volume.restrict Ω,
      ‖dz (fun w => (ψ w : ℂ)) z‖ ≤ Real.sqrt (Δ Φ z / 4) / 2) :
    ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (2 * ψ z - Φ z) ≤
      4 * ∫ z in Ω, ‖g z‖ ^ 2 / (Δ Φ z / 4) * Real.exp (2 * ψ z - Φ z) := by
  set μ := weightedMeasure volume Ω fun z => Real.exp (-Φ z) with hμ
  have hm := hΩ.measurableSet
  have hΦc := hΦ.continuousOn
  have hwc : ContinuousOn (fun z => Real.exp (-Φ z)) Ω :=
    Real.continuous_exp.comp_continuousOn hΦc.neg
  have hwm : AEMeasurable (fun z => Real.exp (-Φ z)) (volume.restrict Ω) := hwc.aemeasurable hm
  have hwp : ∀ z ∈ Ω, 0 < Real.exp (-Φ z) := fun z _ => Real.exp_pos _
  have hμac : μ ≪ volume.restrict Ω := weightedMeasure_absolutelyContinuous
  have hac : volume.restrict Ω ≪ μ := absolutelyContinuous_weightedMeasure hm hwm hwp
  have hΩae : ∀ᵐ z ∂μ, z ∈ Ω := hμac.ae_le (ae_restrict_mem hm)
  have hLc := continuousOn_laplacian_div_four hΩ hΦ
  have hLp : ∀ z ∈ Ω, 0 < Δ Φ z / 4 := fun z hz => by have := hlam z hz; positivity
  have hEc : ContinuousOn (fun z => cexp (ψ z)) Ω :=
    continuous_exp.comp_continuousOn (continuous_ofReal.comp_continuousOn hψ.continuousOn)
  have hψM' : ∀ z ∈ Ω, ψ z ≤ M := fun z hz => (le_abs_self _).trans (hψM z hz)
  have hE : ∀ z ∈ Ω, ‖cexp (ψ z)‖ ≤ Real.exp M := fun z hz => by
    rw [norm_exp_ofReal]; exact Real.exp_le_exp.2 (hψM' z hz)
  have hsqc : ContinuousOn (fun z => (Real.sqrt (Δ Φ z / 4) : ℂ)) Ω :=
    continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hLc)
  have huL : MemLp u 2 μ :=
    (memLp_two_weightedMeasure_iff hm hwm hwp hu.1.aestronglyMeasurable).2
      (hui.congr_fun (fun z _ => mul_comm _ _) hm)
  have hUL : MemLp (fun z => cexp (ψ z) * u z) 2 μ := by
    refine (huL.const_smul (Real.exp M : ℂ)).of_le
      (((hEc.aestronglyMeasurable hm).mono_ac hμac).mul huL.aestronglyMeasurable) ?_
    filter_upwards [hΩae] with z hz
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos M).le]
    exact mul_le_mul_of_nonneg_right (hE z hz) (norm_nonneg _)
  have hgm : AEStronglyMeasurable (fun z => g z / (Real.sqrt (Δ Φ z / 4) : ℂ))
      (volume.restrict Ω) :=
    hu.2.1.aestronglyMeasurable.div₀ (hsqc.aestronglyMeasurable hm)
  have hg0 : MemLp (fun z => g z / (Real.sqrt (Δ Φ z / 4) : ℂ)) 2 μ := by
    rw [memLp_two_weightedMeasure_iff hm hwm hwp hgm]
    refine hg.congr_fun (fun z hz => ?_) hm
    simp only [norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (hLp z hz).le]
    ring
  have hGL : MemLp (fun z => cexp (ψ z) * g z / (Real.sqrt (Δ Φ z / 4) : ℂ)) 2 μ := by
    refine (hg0.const_smul (Real.exp M : ℂ)).of_le
      ((((hEc.aestronglyMeasurable hm).mul hu.2.1.aestronglyMeasurable).div₀
        (hsqc.aestronglyMeasurable hm)).mono_ac hμac) ?_
    filter_upwards [hΩae] with z hz
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, norm_mul (cexp _), norm_mul (_ : ℂ),
      norm_real, Real.norm_of_nonneg (Real.exp_pos M).le]
    exact mul_le_mul_of_nonneg_right (hE z hz) (norm_nonneg _)
  -- `‖e^ψ u‖ ≤ 2 ‖e^ψ g/√λ‖`
  have hmain : ‖hUL.toLp _‖ ≤ 2 * ‖hGL.toLp _‖ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < 4 * Real.exp M := by positivity
    obtain ⟨v, hv⟩ := exists_dbarAdjoint_near hΩ hΦ huL horth (div_pos hε hc)
    have h := norm_exp_mul_le_of_test hΩ hΦ hlam hu huL hψ hψM' hψz hUL hGL v
    have h4 : 4 * (Real.exp M *
        ‖huL.toLp u - linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ) v‖) ≤ ε := by
      calc 4 * (Real.exp M * ‖huL.toLp u - linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ) v‖)
          = (4 * Real.exp M) * ‖huL.toLp u - linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ) v‖ := by
            ring
        _ ≤ (4 * Real.exp M) * (ε / (4 * Real.exp M)) := mul_le_mul_of_nonneg_left hv.le hc.le
        _ = ε := by field_simp
    linarith
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hmain 2
  rw [mul_pow, norm_sq_weightedMeasure (𝕜 := ℂ) hm hwm hwp,
    norm_sq_weightedMeasure (𝕜 := ℂ) hm hwm hwp] at h2
  have hexp : ∀ z, Real.exp (2 * ψ z - Φ z) = Real.exp (ψ z) ^ 2 * Real.exp (-Φ z) := fun z => by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have eU : ∫ z in Ω, Real.exp (-Φ z) * ‖(hUL.toLp _ : Lp ℂ 2 μ) z‖ ^ 2 =
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (2 * ψ z - Φ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hac.ae_le hUL.coeFn_toLp] with z h1
    rw [h1, hexp]
    simp only [norm_mul, norm_exp_ofReal]
    ring
  have eG : ∫ z in Ω, Real.exp (-Φ z) * ‖(hGL.toLp _ : Lp ℂ 2 μ) z‖ ^ 2 =
      ∫ z in Ω, ‖g z‖ ^ 2 / (Δ Φ z / 4) * Real.exp (2 * ψ z - Φ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hac.ae_le hGL.coeFn_toLp, ae_restrict_mem hm] with z h1 hzΩ
    rw [h1, hexp]
    simp only [norm_div, norm_mul, norm_exp_ofReal, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt (hLp z hzΩ).le]
    ring
  rw [eU, eG] at h2
  linarith

/-- PAPER: Main Axler Zheng.tex:81-100
The twisted estimate for `(I − P)F`: if `F ∈ L²(Ω, e^{−Φ})` and `∂̄F = g` weakly with
`g/√λ ∈ L²(Ω, e^{−Φ})`, then `‖e^ψ (I − P)F‖ ≤ 2 ‖e^ψ g/√λ‖`, where `P` is the orthogonal
projection onto the closure of the holomorphic subspace. -/
theorem integral_norm_sq_mul_exp_sub_starProjection_le (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ 2 Φ Ω) (hlam : ∀ z ∈ Ω, 0 < Δ Φ z) {F g : ℂ → ℂ}
    (hF : HasWeakDbar Ω F g)
    (hFL : MemLp F 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)))
    (hg : IntegrableOn (fun z => ‖g z‖ ^ 2 / (Δ Φ z / 4) * Real.exp (-Φ z)) Ω)
    {ψ : ℂ → ℝ} (hψ : LocallyLipschitzOn Ω ψ) {M : ℝ} (hψM : ∀ z ∈ Ω, |ψ z| ≤ M)
    (hψz : ∀ᵐ z ∂volume.restrict Ω,
      ‖dz (fun w => (ψ w : ℂ)) z‖ ≤ Real.sqrt (Δ Φ z / 4) / 2) :
    ∫ z in Ω, ‖(hFL.toLp F - (holomorphicL2 Ω Φ).topologicalClosure.starProjection
        (hFL.toLp F) : Lp ℂ 2 _) z‖ ^ 2 * Real.exp (2 * ψ z - Φ z) ≤
      4 * ∫ z in Ω, ‖g z‖ ^ 2 / (Δ Φ z / 4) * Real.exp (2 * ψ z - Φ z) := by
  have hm := hΩ.measurableSet
  have hΦc := hΦ.continuousOn
  have hwm : AEMeasurable (fun z => Real.exp (-Φ z)) (volume.restrict Ω) :=
    (Real.continuous_exp.comp_continuousOn hΦc.neg).aemeasurable hm
  have hwp : ∀ z ∈ Ω, 0 < Real.exp (-Φ z) := fun z _ => Real.exp_pos _
  have hac := absolutelyContinuous_weightedMeasure hm hwm hwp
  obtain ⟨u, hu, hui, -, horth⟩ :=
    exists_hasWeakDbar_weighted hΩ hΦ hlam hF.2.1.aestronglyMeasurable hg
  have huL : MemLp u 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)) :=
    (memLp_two_weightedMeasure_iff hm hwm hwp hu.1.aestronglyMeasurable).2
      (hui.congr_fun (fun z _ => mul_comm _ _) hm)
  rw [← toLp_eq_sub_starProjection hΩ hΦc hu hF huL hFL horth]
  refine le_of_eq_of_le ?_ (integral_norm_sq_mul_exp_le hΩ hΦ hlam hu hui horth hg hψ hψM hψz)
  refine integral_congr_ae ?_
  filter_upwards [hac.ae_le huL.coeFn_toLp] with z h
  rw [h]

end Complex
