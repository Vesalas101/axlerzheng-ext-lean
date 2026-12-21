import AxlerZhengPaper.Analysis.WeightedDbar
import AxlerZhengPaper.Analysis.WeakDbar
import AxlerZhengPaper.Analysis.RieszRange
import AxlerZhengPaper.Analysis.WeightedL2
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# L² existence for ∂̄ with a weight (Hörmander)

Let `Ω ⊆ ℂ` be open and `Φ` real and `C²` on `Ω` with `λ = ΔΦ/4 > 0` on `Ω`. For every `g` with
`∫_Ω |g|²/λ e^{−Φ} < ∞` there is `u` with `∂u/∂z̄ = g` weakly on `Ω`,
`∫_Ω |u|² e^{−Φ} ≤ ∫_Ω |g|²/λ e^{−Φ}`, and `u` orthogonal in `L²(Ω, e^{−Φ})` to every
holomorphic function there (`Complex.exists_hasWeakDbar_weighted`).

Proof: the test space is `C²` functions with compact support in `Ω`, mapped into
`L²(Ω, e^{−Φ})` by the formal adjoint `D v = −v_z + Φ_z v`. The coercive identity gives
`|⟨v, g⟩| ≤ ‖g/√λ‖ ‖D v‖`; Riesz representation through the range of `D`
(`exists_inner_eq_of_norm_le`) gives `u` with `⟨u, D v⟩ = ⟨g, v⟩`. Testing with
`v = conj(φ) e^{Φ}` gives the weak equation.
-/

open MeasureTheory Set Filter ComplexConjugate InnerProductSpace Laplacian
open scoped InnerProductSpace ContDiff

namespace Complex

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The test space: `C²` functions with compact support in `Ω`. -/
def dbarTestSpace (Ω : Set ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {v | ContDiff ℝ 2 v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun {v w} hv hw =>
    ⟨hv.1.add hw.1, hv.2.1.add hw.2.1, (tsupport_add v w).trans (union_subset hv.2.2 hw.2.2)⟩
  smul_mem' := fun c v hv =>
    ⟨hv.1.const_smul c, hv.2.1.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) v).trans hv.2.2⟩

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
A linear family of square-integrable functions, as a linear map into `L²`. -/
noncomputable def linearToLp {M : Type*} [AddCommGroup M] [Module ℂ M] {μ : Measure ℂ}
    (L : M →ₗ[ℂ] (ℂ → ℂ)) (h : ∀ m, MemLp (L m) 2 μ) : M →ₗ[ℂ] Lp ℂ 2 μ where
  toFun m := (h m).toLp
  map_add' a b := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (by rw [map_add])
  map_smul' c a := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (by rw [map_smul])

variable {Ω : Set ℂ} {Φ : ℂ → ℝ}

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`λ = ΔΦ/4` is continuous on `Ω` for `Φ` of class `C²`. -/
theorem continuousOn_laplacian_div_four (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω) :
    ContinuousOn (fun z => Δ Φ z / 4) Ω := by
  have hΦc : ContDiffOn ℝ (1 + 1) (fun w => (Φ w : ℂ)) Ω :=
    (show (2 : WithTop ℕ∞) = 1 + 1 by norm_num) ▸ ofRealCLM.contDiff.comp_contDiffOn hΦ
  have h1 : ContDiffOn ℝ (0 + 1) (dz fun w => (Φ w : ℂ)) Ω := by simpa using hΦc.dz hΩ
  have hc := (h1.dzbar hΩ).continuousOn
  have hc' : ContinuousOn (fun z => ((Δ Φ z / 4 : ℝ) : ℂ)) Ω :=
    hc.congr fun z hz => (dzbar_dz_ofReal (hΦ.contDiffAt (hΩ.mem_nhds hz))).symm
  refine (continuous_re.comp_continuousOn hc').congr fun z _ => ?_
  simp only [Function.comp_apply, ofReal_re]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
A function continuous on `Ω` and vanishing off a compact subset of `Ω` lies in
`L²(Ω, e^{−Φ})`. -/
theorem memLp_weighted_of_continuousOn (hΩ : IsOpen Ω) (hΦ : ContinuousOn Φ Ω) {f : ℂ → ℂ}
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hf : ContinuousOn f Ω)
    (hz : ∀ z ∉ K, f z = 0) :
    MemLp f 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)) := by
  have hw : ContinuousOn (fun z => Real.exp (-Φ z)) Ω :=
    Real.continuous_exp.comp_continuousOn hΦ.neg
  rw [memLp_two_weightedMeasure_iff hΩ.measurableSet (hw.aemeasurable hΩ.measurableSet)
    (fun z _ => Real.exp_pos _) (hf.aestronglyMeasurable hΩ.measurableSet)]
  exact (integrable_of_continuousOn_of_eq_zero hK hKΩ (hw.mul (hf.norm.pow 2))
    fun z hz' => by simp [hz z hz']).integrableOn

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate) -/
theorem linearToLp_apply {M : Type*} [AddCommGroup M] [Module ℂ M] {μ : Measure ℂ}
    (L : M →ₗ[ℂ] (ℂ → ℂ)) (h : ∀ m, MemLp (L m) 2 μ) (m : M) :
    linearToLp L h m = (h m).toLp (L m) := rfl

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The formal adjoint `D` on the test space. -/
noncomputable def dbarAdjointLinear (Ω : Set ℂ) (Φ : ℂ → ℝ) :
    dbarTestSpace Ω →ₗ[ℂ] (ℂ → ℂ) where
  toFun v := dbarAdjoint Φ v
  map_add' v w := by
    funext z
    exact dbarAdjoint_add (v.2.1.differentiable two_ne_zero z)
      (w.2.1.differentiable two_ne_zero z)
  map_smul' c v := by
    funext z
    exact dbarAdjoint_const_mul (v.2.1.differentiable two_ne_zero z) c

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Multiplication by `√λ` on the test space. -/
noncomputable def sqrtLaplacianLinear (Ω : Set ℂ) (Φ : ℂ → ℝ) :
    dbarTestSpace Ω →ₗ[ℂ] (ℂ → ℂ) where
  toFun v z := (Real.sqrt (Δ Φ z / 4) : ℂ) * (v : ℂ → ℂ) z
  map_add' v w := by funext z; exact mul_add _ _ _
  map_smul' c v := by funext z; exact mul_left_comm _ _ _

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate) -/
theorem memLp_dbarAdjointLinear (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω)
    (v : dbarTestSpace Ω) :
    MemLp (dbarAdjointLinear Ω Φ v) 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)) :=
  memLp_weighted_of_continuousOn hΩ hΦ.continuousOn v.2.2.1 v.2.2.2
    (ContDiffOn.dbarAdjoint (n := 0) hΩ (by simpa using hΦ.of_le one_le_two)
      (by simpa using v.2.1.contDiffOn.of_le one_le_two)).continuousOn
    fun _ hz => dbarAdjoint_eq_zero_of_notMem_tsupport hz

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate) -/
theorem memLp_sqrtLaplacianLinear (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω)
    (v : dbarTestSpace Ω) :
    MemLp (sqrtLaplacianLinear Ω Φ v) 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)) :=
  memLp_weighted_of_continuousOn hΩ hΦ.continuousOn v.2.2.1 v.2.2.2
    ((continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_laplacian_div_four hΩ hΦ))).mul v.2.1.continuous.continuousOn)
    fun _ hz => by
      simp only [sqrtLaplacianLinear, LinearMap.coe_mk, AddHom.coe_mk,
        image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Representatives of `L²(Ω, e^{−Φ})` classes agree with the functions almost everywhere on `Ω`. -/
theorem ae_toLp_weighted (hΩ : IsOpen Ω) (hΦ : ContinuousOn Φ Ω) {f : ℂ → ℂ}
    (hf : MemLp f 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z))) :
    hf.toLp f =ᵐ[volume.restrict Ω] f :=
  (absolutelyContinuous_weightedMeasure hΩ.measurableSet
    ((Real.continuous_exp.comp_continuousOn hΦ.neg).aemeasurable hΩ.measurableSet)
    (fun _ _ => Real.exp_pos _)).ae_le hf.coeFn_toLp

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`‖√λ v‖ ≤ ‖D v‖` in `L²(Ω, e^{−Φ})`, from the coercive identity. -/
theorem norm_sqrtLaplacian_le (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω)
    (hlam : ∀ z ∈ Ω, 0 < Δ Φ z) (v : dbarTestSpace Ω) :
    ‖linearToLp _ (memLp_sqrtLaplacianLinear hΩ hΦ) v‖ ≤
      ‖linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ) v‖ := by
  have hm := hΩ.measurableSet
  have hwm : AEMeasurable (fun z => Real.exp (-Φ z)) (volume.restrict Ω) :=
    (Real.continuous_exp.comp_continuousOn hΦ.continuousOn.neg).aemeasurable hm
  have hwp : ∀ z ∈ Ω, 0 < Real.exp (-Φ z) := fun z _ => Real.exp_pos _
  obtain ⟨hv2, hvc, hvΩ⟩ := v.2
  have hvz : ∀ z ∉ Ω, (v : ℂ → ℂ) z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hvΩ h)
  have hDz : ∀ z ∉ Ω, dbarAdjoint Φ v z = 0 := fun z hz =>
    dbarAdjoint_eq_zero_of_notMem_tsupport fun h => hz (hvΩ h)
  have hS : ‖linearToLp _ (memLp_sqrtLaplacianLinear hΩ hΦ) v‖ ^ 2 =
      ∫ z, Δ Φ z / 4 * ‖(v : ℂ → ℂ) z‖ ^ 2 * Real.exp (-Φ z) := by
    rw [norm_sq_weightedMeasure (𝕜 := ℂ) hm hwm hwp,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (f := fun z => Δ Φ z / 4 * ‖(v : ℂ → ℂ) z‖ ^ 2 * Real.exp (-Φ z))
        (fun z hz => by simp [hvz z hz])]
    refine integral_congr_ae ?_
    filter_upwards [ae_toLp_weighted hΩ hΦ.continuousOn (memLp_sqrtLaplacianLinear hΩ hΦ v),
      ae_restrict_mem hm] with z hz hzΩ
    rw [linearToLp_apply, hz]
    simp only [sqrtLaplacianLinear, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg (hlam z hzΩ).le zero_le_four)]
    ring
  have hD : ‖linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ) v‖ ^ 2 =
      ∫ z, ‖dbarAdjoint Φ v z‖ ^ 2 * Real.exp (-Φ z) := by
    rw [norm_sq_weightedMeasure (𝕜 := ℂ) hm hwm hwp,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (f := fun z => ‖dbarAdjoint Φ v z‖ ^ 2 * Real.exp (-Φ z))
        (fun z hz => by simp [hDz z hz])]
    refine integral_congr_ae ?_
    filter_upwards [ae_toLp_weighted hΩ hΦ.continuousOn (memLp_dbarAdjointLinear hΩ hΦ v)]
      with z hz
    rw [linearToLp_apply, hz]
    simp only [dbarAdjointLinear, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hc := integral_norm_dbarAdjoint_sq hΩ hΦ hv2.contDiffOn hvc hvΩ
  have h0 : 0 ≤ ∫ z, ‖dzbar (v : ℂ → ℂ) z‖ ^ 2 * Real.exp (-Φ z) :=
    integral_nonneg fun z => by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [hS, hD, hc]
  linarith

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The variational identity `⟨u, D v⟩_Φ = ⟨g, v⟩_Φ` for all test functions `v` gives the weak
equation `∫ u ∂̄φ = −∫ g φ` (test with `v = conj(φ) e^{Φ}`). -/
theorem integral_mul_dzbar_eq_of_variational (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω)
    {u g : ℂ → ℂ}
    (hvar : ∀ v : dbarTestSpace Ω,
      ∫ z in Ω, u z * conj (dbarAdjoint Φ v z) * (Real.exp (-Φ z) : ℂ) =
        ∫ z in Ω, g z * conj ((v : ℂ → ℂ) z) * (Real.exp (-Φ z) : ℂ))
    (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z, u z * dzbar φ z = -∫ z, g z * φ z := by
  have hm := hΩ.measurableSet
  have hcw : ∀ z, ((Real.exp (-Φ z) : ℝ) : ℂ) = cexp (-(Φ z : ℂ)) := fun z => by
    rw [ofReal_exp, ofReal_neg]
  set v : ℂ → ℂ := fun z => conj (φ z) * cexp (Φ z) with hv
  have hsupp : tsupport v ⊆ tsupport φ :=
    closure_mono fun z hz h0 => hz (by simp [hv, show φ z = 0 from h0])
  have hvΩ := hsupp.trans hφΩ
  have hvC : ContDiffOn ℝ 2 v Ω :=
    ((conjCLE.contDiff.comp (by simpa using contDiff_infty.1 hφ 2)).contDiffOn).mul
      (ofRealCLM.contDiff.comp_contDiffOn hΦ).cexp
  have hvt : v ∈ dbarTestSpace Ω :=
    ⟨hvC.contDiff_of_tsupport_subset hΩ hvΩ,
      IsCompact.of_isClosed_subset hφc (isClosed_tsupport _) hsupp, hvΩ⟩
  have hfun : (fun w => conj (v w) * cexp (-(Φ w : ℂ))) = φ := by
    funext w
    simp only [hv, map_mul, conj_conj, ← exp_conj, conj_ofReal]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, exp_zero, mul_one]
  have hd : ∀ z ∈ Ω, dzbar φ z = -(conj (dbarAdjoint Φ v z) * cexp (-(Φ z : ℂ))) :=
    fun z hz => by
      rw [← hfun]
      exact dzbar_conj_mul_cexp_neg hΩ (hΦ.of_le one_le_two) (hvC.of_le one_le_two) hz
  have h := hvar ⟨v, hvt⟩
  have hL : ∫ z in Ω, u z * conj (dbarAdjoint Φ v z) * (Real.exp (-Φ z) : ℂ) =
      -∫ z, u z * dzbar φ z := by
    rw [← integral_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (f := fun z => -(u z * dzbar φ z)) fun z hz => by
        simp [dzbar_eq_zero_of_notMem_tsupport fun h' => hz (hφΩ h')]]
    refine setIntegral_congr_fun hm fun z hz => ?_
    simp only [hd z hz, hcw]; ring
  have hR : ∫ z in Ω, g z * conj (v z) * (Real.exp (-Φ z) : ℂ) = ∫ z, g z * φ z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (f := fun z => g z * φ z) fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport fun h' => hz (hφΩ h')]]
    refine setIntegral_congr_fun hm fun z _ => ?_
    rw [hcw, mul_assoc, congrFun hfun z]
  rw [hL, hR] at h
  rw [← h, neg_neg]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Hörmander's L² existence theorem for `∂̄` on a planar open set. For `Φ` real and `C²` on `Ω`
with `λ = ΔΦ/4 > 0` and `∫_Ω |g|²/λ e^{−Φ} < ∞`, some `u` solves `∂u/∂z̄ = g` weakly on `Ω`
with `∫_Ω |u|² e^{−Φ} ≤ ∫_Ω |g|²/λ e^{−Φ}`, and `u` is orthogonal in `L²(Ω, e^{−Φ})` to every
square-integrable holomorphic function. -/
theorem exists_hasWeakDbar_weighted (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω)
    (hlam : ∀ z ∈ Ω, 0 < Δ Φ z) {g : ℂ → ℂ}
    (hgm : AEStronglyMeasurable g (volume.restrict Ω))
    (hg : IntegrableOn (fun z => ‖g z‖ ^ 2 / (Δ Φ z / 4) * Real.exp (-Φ z)) Ω) :
    ∃ u : ℂ → ℂ, HasWeakDbar Ω u g ∧
      IntegrableOn (fun z => ‖u z‖ ^ 2 * Real.exp (-Φ z)) Ω ∧
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-Φ z) ≤
        ∫ z in Ω, ‖g z‖ ^ 2 / (Δ Φ z / 4) * Real.exp (-Φ z) ∧
      ∀ h : ℂ → ℂ, DifferentiableOn ℂ h Ω →
        IntegrableOn (fun z => ‖h z‖ ^ 2 * Real.exp (-Φ z)) Ω →
          ∫ z in Ω, u z * conj (h z) * Real.exp (-Φ z) = 0 := by
  have hm := hΩ.measurableSet
  have hΦc := hΦ.continuousOn
  have hwc : ContinuousOn (fun z => Real.exp (-Φ z)) Ω :=
    Real.continuous_exp.comp_continuousOn hΦc.neg
  have hwm : AEMeasurable (fun z => Real.exp (-Φ z)) (volume.restrict Ω) := hwc.aemeasurable hm
  have hwp : ∀ z ∈ Ω, 0 < Real.exp (-Φ z) := fun z _ => Real.exp_pos _
  have hLc := continuousOn_laplacian_div_four hΩ hΦ
  have hLp : ∀ z ∈ Ω, 0 < Δ Φ z / 4 := fun z hz => by have := hlam z hz; positivity
  have hcw : ∀ z, ((Real.exp (-Φ z) : ℝ) : ℂ) = cexp (-(Φ z : ℂ)) := fun z => by
    rw [ofReal_exp, ofReal_neg]
  -- the datum `g / √λ`
  set c : ℂ → ℂ := fun z => (((Real.sqrt (Δ Φ z / 4))⁻¹ : ℝ) : ℂ) with hc
  have hcc : ContinuousOn c Ω := continuous_ofReal.comp_continuousOn
    ((Real.continuous_sqrt.comp_continuousOn hLc).inv₀ fun z hz =>
      (Real.sqrt_pos.2 (hLp z hz)).ne')
  have hbm : AEStronglyMeasurable (fun z => c z * g z) (volume.restrict Ω) :=
    (hcc.aestronglyMeasurable hm).mul hgm
  have hnc : ∀ z ∈ Ω, ‖c z‖ ^ 2 = (Δ Φ z / 4)⁻¹ := fun z hz => by
    simp only [hc, norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (hLp z hz).le]
  have hcs : ∀ z ∈ Ω, c z * (Real.sqrt (Δ Φ z / 4) : ℂ) = 1 := fun z hz => by
    simp only [hc, ← ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 (hLp z hz)).ne', ofReal_one]
  have hb : MemLp (fun z => c z * g z) 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)) := by
    rw [memLp_two_weightedMeasure_iff hm hwm hwp hbm]
    refine hg.congr_fun (fun z hz => ?_) hm
    simp only [norm_mul, mul_pow, hnc z hz]; ring
  -- Riesz representation through the range of `D`
  obtain ⟨uL, hun, hrep, horth⟩ := exists_inner_eq_of_norm_le
    (linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ))
    ((innerSL ℂ (hb.toLp _) : Lp ℂ 2 _ →L[ℂ] ℂ).toLinearMap ∘ₗ
      linearToLp _ (memLp_sqrtLaplacianLinear hΩ hΦ)) (norm_nonneg (hb.toLp _))
    fun v => (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left (norm_sqrtLaplacian_le hΩ hΦ hlam v) (norm_nonneg _))
  set u : ℂ → ℂ := (uL : ℂ → ℂ) with hu
  have huae : AEStronglyMeasurable u (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable uL).mono_ac (absolutelyContinuous_weightedMeasure hm hwm hwp)
  have huint : IntegrableOn (fun z => Real.exp (-Φ z) * ‖u z‖ ^ 2) Ω :=
    (memLp_two_weightedMeasure_iff hm hwm hwp huae).1 (Lp.memLp uL)
  -- the variational identity `⟨u, D v⟩ = ⟨g, v⟩` on `Ω`
  have hvar : ∀ v : dbarTestSpace Ω,
      ∫ z in Ω, u z * conj (dbarAdjoint Φ v z) * (Real.exp (-Φ z) : ℂ) =
        ∫ z in Ω, g z * conj ((v : ℂ → ℂ) z) * (Real.exp (-Φ z) : ℂ) := by
    intro v
    have h := hrep v
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply] at h
    rw [inner_weightedMeasure hm hwm hwp, inner_weightedMeasure hm hwm hwp] at h
    have h1 : ∫ z in Ω, Real.exp (-Φ z) • ⟪uL z, linearToLp _
          (memLp_dbarAdjointLinear hΩ hΦ) v z⟫_ℂ =
        ∫ z in Ω, conj (u z * conj (dbarAdjoint Φ v z) * (Real.exp (-Φ z) : ℂ)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_toLp_weighted hΩ hΦc (memLp_dbarAdjointLinear hΩ hΦ v)] with z hz
      rw [linearToLp_apply, hz]
      simp only [dbarAdjointLinear, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply',
        real_smul, map_mul, conj_conj, conj_ofReal, hu]
      ring
    have h2 : ∫ z in Ω, Real.exp (-Φ z) • ⟪(hb.toLp _ : Lp ℂ 2 _) z, linearToLp _
          (memLp_sqrtLaplacianLinear hΩ hΦ) v z⟫_ℂ =
        ∫ z in Ω, conj (g z * conj ((v : ℂ → ℂ) z) * (Real.exp (-Φ z) : ℂ)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_toLp_weighted hΩ hΦc hb,
        ae_toLp_weighted hΩ hΦc (memLp_sqrtLaplacianLinear hΩ hΦ v), ae_restrict_mem hm]
        with z hz1 hz2 hzΩ
      rw [hz1, linearToLp_apply, hz2]
      simp only [sqrtLaplacianLinear, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply',
        real_smul, map_mul, conj_conj, conj_ofReal, hc]
      have := hcs z hzΩ
      simp only [hc] at this
      linear_combination ((Real.exp (-Φ z) : ℂ) * conj (g z) * (v : ℂ → ℂ) z) * this
    rw [h1, h2, integral_conj, integral_conj] at h
    exact (RingHom.injective (starRingEnd ℂ)) h
  have hweak := integral_mul_dzbar_eq_of_variational hΩ hΦ hvar
  refine ⟨u, ⟨locallyIntegrableOn_of_integrableOn_mul_sq hΩ huae hwc hwp huint,
    locallyIntegrableOn_of_integrableOn_mul_sq (ρ := fun z => Real.exp (-Φ z) / (Δ Φ z / 4))
      hΩ hgm (hwc.div hLc fun z hz => (hLp z hz).ne')
      (fun z hz => div_pos (hwp z hz) (hLp z hz))
      (hg.congr_fun (fun z _ => by ring) hm), hweak⟩,
    huint.congr_fun (fun z _ => mul_comm _ _) hm, ?_, ?_⟩
  · -- the bound
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hun 2
    rw [norm_sq_weightedMeasure (𝕜 := ℂ) hm hwm hwp,
      norm_sq_weightedMeasure (𝕜 := ℂ) hm hwm hwp] at h2
    calc ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-Φ z)
        = ∫ z in Ω, Real.exp (-Φ z) * ‖uL z‖ ^ 2 :=
          setIntegral_congr_fun hm fun z _ => mul_comm _ _
      _ ≤ _ := h2
      _ = ∫ z in Ω, ‖g z‖ ^ 2 / (Δ Φ z / 4) * Real.exp (-Φ z) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_toLp_weighted hΩ hΦc hb, ae_restrict_mem hm] with z hz hzΩ
          rw [hz]
          simp only [norm_mul, mul_pow, hnc z hzΩ]; ring
  · -- orthogonality to holomorphic functions
    intro h hh hhi
    have hhm : AEStronglyMeasurable h (volume.restrict Ω) := hh.continuousOn.aestronglyMeasurable hm
    have hhL : MemLp h 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)) :=
      (memLp_two_weightedMeasure_iff hm hwm hwp hhm).2
        (hhi.congr_fun (fun z _ => mul_comm _ _) hm)
    have hh1 : ContDiffOn ℝ 1 h Ω := (hh.contDiffOn hΩ).restrict_scalars ℝ
    have hzero : ∀ v : dbarTestSpace Ω,
        ⟪hhL.toLp h, linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ) v⟫_ℂ = 0 := by
      intro v
      obtain ⟨hv2, hvc, hvΩ⟩ := v.2
      have hibp := integral_dzbar_mul_conj_weight hΩ (hΦ.of_le one_le_two) hh1
        (hv2.contDiffOn.of_le one_le_two) hvc hvΩ
      have hl0 : ∫ z, dzbar h z * conj ((v : ℂ → ℂ) z) * (Real.exp (-Φ z) : ℂ) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ Ω
        · simp [dzbar_eq_zero_of_differentiableAt ((hh z hz).differentiableAt (hΩ.mem_nhds hz))]
        · simp [image_eq_zero_of_notMem_tsupport fun h' => hz (hvΩ h')]
      rw [hl0, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun z hz => by
        simp [dbarAdjoint_eq_zero_of_notMem_tsupport fun h' => hz (hvΩ h')]] at hibp
      rw [inner_weightedMeasure hm hwm hwp]
      have e : ∫ z in Ω, Real.exp (-Φ z) • ⟪(hhL.toLp h : Lp ℂ 2 _) z,
            linearToLp _ (memLp_dbarAdjointLinear hΩ hΦ) v z⟫_ℂ =
          ∫ z in Ω, conj (h z * conj (dbarAdjoint Φ v z) * (Real.exp (-Φ z) : ℂ)) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_toLp_weighted hΩ hΦc hhL,
          ae_toLp_weighted hΩ hΦc (memLp_dbarAdjointLinear hΩ hΦ v)] with z h1 h2
        rw [h1, linearToLp_apply, h2]
        simp only [dbarAdjointLinear, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply',
          real_smul, map_mul, conj_conj, conj_ofReal]
        ring
      rw [e, integral_conj, ← hibp, map_zero]
    have h0 := horth _ hzero
    rw [inner_weightedMeasure hm hwm hwp] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [ae_toLp_weighted hΩ hΦc hhL] with z h1
    rw [h1]
    simp only [RCLike.inner_apply', real_smul, hu]
    ring

end Complex
