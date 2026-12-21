import AxlerZhengPaper.Analysis.WeylDbar
import AxlerZhengPaper.Analysis.WeightedDbarExistence

/-!
# The L²-minimal solution of ∂̄ is `(I − P)F`

Let `P` be the orthogonal projection of `L²(Ω, e^{−Φ})` onto the closure of its holomorphic
subspace `holomorphicL2 Ω Φ`. If `u` and `F` in `L²(Ω, e^{−Φ})` both solve `∂̄· = g` weakly on `Ω`
and `u` is orthogonal to every square-integrable holomorphic function, then `u = F − P F`
(`Complex.toLp_eq_sub_starProjection`). The solution of `Complex.exists_hasWeakDbar_weighted` is
such a `u` (`Complex.exists_hasWeakDbar_weighted_eq_sub_starProjection`).

The key step is that `F − u` is weakly `∂̄`-closed, hence holomorphic by Weyl's lemma
(`Complex.HasWeakDbar.exists_differentiableOn_ae_eq`). The holomorphic subspace is in fact closed
(pointwise Bergman bounds), so `P` is the weighted Bergman projection; that closedness is not
needed here.
-/

open MeasureTheory Set Filter ComplexConjugate InnerProductSpace Laplacian
open scoped InnerProductSpace ContDiff

namespace Complex

variable {Ω : Set ℂ} {Φ : ℂ → ℝ}

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
A locally integrable function times `∂̄` of a test function is integrable. -/
theorem integrable_mul_dzbar {f : ℂ → ℂ} (hf : LocallyIntegrableOn f Ω) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Integrable fun z => f z * dzbar φ z := by
  have hi : IntegrableOn f (tsupport φ) := hf.integrableOn_compact_subset hφΩ hφc
  have hc : ContinuousOn (dzbar φ) (tsupport φ) :=
    ((show ContDiff ℝ (0 + 1) φ by simpa using hφ).contDiffOn.dzbar isOpen_univ).continuousOn.mono
      (subset_univ _)
  exact (hi.mul_continuousOn hc hφc).integrable_of_forall_notMem_eq_zero fun z hz => by
    simp [dzbar_eq_zero_of_notMem_tsupport hz]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The difference of two weak solutions of `∂̄· = g` is weakly `∂̄`-closed. -/
theorem HasWeakDbar.sub {u F g : ℂ → ℂ} (hF : HasWeakDbar Ω F g) (hu : HasWeakDbar Ω u g) :
    HasWeakDbar Ω (fun z => F z - u z) 0 := by
  refine ⟨hF.1.sub hu.1, (integrable_zero ℂ ℂ volume).locallyIntegrable.locallyIntegrableOn _,
    fun φ hφ hφc hφΩ => ?_⟩
  have h1 : ContDiff ℝ 1 φ := by simpa using contDiff_infty.1 hφ 1
  simp_rw [sub_mul]
  rw [integral_sub (integrable_mul_dzbar hF.1 h1 hφc hφΩ) (integrable_mul_dzbar hu.1 h1 hφc hφΩ),
    hF.2.2 φ hφ hφc hφΩ, hu.2.2 φ hφ hφc hφΩ]
  simp

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Two weak solutions of `∂̄· = g` in `L²(Ω, e^{−Φ})` differ almost everywhere by a holomorphic
function in `L²(Ω, e^{−Φ})`. -/
theorem HasWeakDbar.sub_ae_eq_differentiableOn (hΩ : IsOpen Ω) (hΦ : ContinuousOn Φ Ω)
    {u F g : ℂ → ℂ} (hu : HasWeakDbar Ω u g) (hF : HasWeakDbar Ω F g)
    (hui : IntegrableOn (fun z => ‖u z‖ ^ 2 * Real.exp (-Φ z)) Ω)
    (hFi : IntegrableOn (fun z => ‖F z‖ ^ 2 * Real.exp (-Φ z)) Ω) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h Ω ∧
      IntegrableOn (fun z => ‖h z‖ ^ 2 * Real.exp (-Φ z)) Ω ∧
      (fun z => F z - u z) =ᵐ[volume.restrict Ω] h := by
  obtain ⟨h, hh, hae⟩ := (hF.sub hu).exists_differentiableOn_ae_eq hΩ
  refine ⟨h, hh, ?_, hae⟩
  have hm : AEStronglyMeasurable (fun z => ‖h z‖ ^ 2 * Real.exp (-Φ z)) (volume.restrict Ω) :=
    ((hh.continuousOn.norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn hΦ.neg)).aestronglyMeasurable hΩ.measurableSet
  refine ((hFi.add hui).const_mul 2).mono' hm ?_
  filter_upwards [hae] with z hz
  rw [← hz, Real.norm_of_nonneg (by positivity)]
  have h1 := norm_sub_le (F z) (u z)
  have h2 : ‖F z - u z‖ ^ 2 ≤ 2 * (‖F z‖ ^ 2 + ‖u z‖ ^ 2) := by
    nlinarith [norm_nonneg (F z - u z), sq_nonneg (‖F z‖ - ‖u z‖)]
  have he := (Real.exp_pos (-Φ z)).le
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The holomorphic subspace of `L²(Ω, e^{−Φ})`: classes with a holomorphic representative. -/
def holomorphicL2 (Ω : Set ℂ) (Φ : ℂ → ℝ) :
    Submodule ℂ (Lp ℂ 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z))) where
  carrier := {f | ∃ h : ℂ → ℂ, DifferentiableOn ℂ h Ω ∧
    (f : ℂ → ℂ) =ᵐ[weightedMeasure volume Ω fun z => Real.exp (-Φ z)] h}
  zero_mem' := ⟨0, by simp, Lp.coeFn_zero _ _ _⟩
  add_mem' := fun ⟨h₁, d₁, e₁⟩ ⟨h₂, d₂, e₂⟩ =>
    ⟨h₁ + h₂, d₁.add d₂, (Lp.coeFn_add _ _).trans (e₁.add e₂)⟩
  smul_mem' := fun c _ ⟨h, d, e⟩ =>
    ⟨c • h, d.const_smul c, (Lp.coeFn_smul _ _).trans (e.const_smul c)⟩

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
**The minimal solution is `(I − P)F`.** If `u, F ∈ L²(Ω, e^{−Φ})` both solve `∂̄· = g` weakly on
`Ω` and `u` is orthogonal to the square-integrable holomorphic functions, then `u = F − P F`, where
`P` is the orthogonal projection onto the closure of `holomorphicL2 Ω Φ`. -/
theorem toLp_eq_sub_starProjection (hΩ : IsOpen Ω) (hΦ : ContinuousOn Φ Ω) {u F g : ℂ → ℂ}
    (hu : HasWeakDbar Ω u g) (hF : HasWeakDbar Ω F g)
    (huL : MemLp u 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)))
    (hFL : MemLp F 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)))
    (horth : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h Ω →
      IntegrableOn (fun z => ‖h z‖ ^ 2 * Real.exp (-Φ z)) Ω →
        ∫ z in Ω, u z * conj (h z) * Real.exp (-Φ z) = 0) :
    huL.toLp u = hFL.toLp F -
      (holomorphicL2 Ω Φ).topologicalClosure.starProjection (hFL.toLp F) := by
  have hm := hΩ.measurableSet
  have hwm : AEMeasurable (fun z => Real.exp (-Φ z)) (volume.restrict Ω) :=
    (Real.continuous_exp.comp_continuousOn hΦ.neg).aemeasurable hm
  have hwp : ∀ z ∈ Ω, 0 < Real.exp (-Φ z) := fun z _ => Real.exp_pos _
  have hac := absolutelyContinuous_weightedMeasure hm hwm hwp
  set K := (holomorphicL2 Ω Φ).topologicalClosure
  have : CompleteSpace K := (holomorphicL2 Ω Φ).isClosed_topologicalClosure.completeSpace_coe
  have hint : ∀ {f : ℂ → ℂ}, HasWeakDbar Ω f g →
      MemLp f 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)) →
        IntegrableOn (fun z => ‖f z‖ ^ 2 * Real.exp (-Φ z)) Ω := fun hf hfL =>
    ((memLp_two_weightedMeasure_iff hm hwm hwp hf.1.aestronglyMeasurable).1 hfL).congr_fun
      (fun z _ => mul_comm _ _) hm
  obtain ⟨h, hh, -, hae⟩ := hu.sub_ae_eq_differentiableOn hΩ hΦ hF (hint hu huL) (hint hF hFL)
  have hmem : hFL.toLp F - huL.toLp u ∈ holomorphicL2 Ω Φ :=
    ⟨h, hh, (Lp.coeFn_sub _ _).trans ((hFL.coeFn_toLp.sub huL.coeFn_toLp).trans
      (weightedMeasure_absolutelyContinuous.ae_le hae))⟩
  have horthL : ∀ w ∈ holomorphicL2 Ω Φ, ⟪huL.toLp u, w⟫_ℂ = 0 := by
    rintro w ⟨k, hk, hwk⟩
    have hkL := (Lp.memLp w).ae_eq hwk
    have hki : IntegrableOn (fun z => ‖k z‖ ^ 2 * Real.exp (-Φ z)) Ω :=
      ((memLp_two_weightedMeasure_iff hm hwm hwp (hk.continuousOn.aestronglyMeasurable hm)).1
        hkL).congr_fun (fun z _ => mul_comm _ _) hm
    rw [inner_weightedMeasure hm hwm hwp]
    calc _ = ∫ z in Ω, conj (u z * conj (k z) * Real.exp (-Φ z)) := by
          refine integral_congr_ae ?_
          filter_upwards [hac.ae_le huL.coeFn_toLp, hac.ae_le hwk] with z h1 h2
          rw [h1, h2]
          simp only [RCLike.inner_apply', real_smul, map_mul, conj_conj, conj_ofReal]
          ring
      _ = 0 := by rw [integral_conj, horth k hk hki, map_zero]
  have horthK : ∀ w ∈ K, ⟪huL.toLp u, w⟫_ℂ = 0 := fun w hw => by
    have hS : holomorphicL2 Ω Φ ≤
        LinearMap.ker ((innerSL ℂ (huL.toLp u) : _ →L[ℂ] ℂ) : _ →ₗ[ℂ] ℂ) := fun w hw => by
      simpa using horthL w hw
    simpa using (holomorphicL2 Ω Φ).topologicalClosure_minimal hS
      (ContinuousLinearMap.isClosed_ker _) hw
  have hP := K.eq_starProjection_of_mem_of_inner_eq_zero
    ((holomorphicL2 Ω Φ).le_topologicalClosure hmem)
    fun w hw => by rw [sub_sub_cancel]; exact horthK w hw
  rw [hP, sub_sub_cancel]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The solution of the weighted `∂̄` problem is `(I − P)F` for every `F ∈ L²(Ω, e^{−Φ})` with
`∂̄F = g` weakly on `Ω`. -/
theorem exists_hasWeakDbar_weighted_eq_sub_starProjection (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ 2 Φ Ω) (hlam : ∀ z ∈ Ω, 0 < Δ Φ z) {g : ℂ → ℂ}
    (hgm : AEStronglyMeasurable g (volume.restrict Ω))
    (hg : IntegrableOn (fun z => ‖g z‖ ^ 2 / (Δ Φ z / 4) * Real.exp (-Φ z)) Ω) :
    ∃ u : ℂ → ℂ, HasWeakDbar Ω u g ∧
      ∃ huL : MemLp u 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)),
      ∫ z in Ω, ‖u z‖ ^ 2 * Real.exp (-Φ z) ≤
        ∫ z in Ω, ‖g z‖ ^ 2 / (Δ Φ z / 4) * Real.exp (-Φ z) ∧
      ∀ F : ℂ → ℂ, HasWeakDbar Ω F g →
        ∀ hFL : MemLp F 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)),
          huL.toLp u = hFL.toLp F -
            (holomorphicL2 Ω Φ).topologicalClosure.starProjection (hFL.toLp F) := by
  obtain ⟨u, hu, hui, hbd, horth⟩ := exists_hasWeakDbar_weighted hΩ hΦ hlam hgm hg
  have hm := hΩ.measurableSet
  have hΦc := hΦ.continuousOn
  have huL : MemLp u 2 (weightedMeasure volume Ω fun z => Real.exp (-Φ z)) :=
    (memLp_two_weightedMeasure_iff hm
      ((Real.continuous_exp.comp_continuousOn hΦc.neg).aemeasurable hm)
      (fun z _ => Real.exp_pos _) hu.1.aestronglyMeasurable).2
      (hui.congr_fun (fun z _ => mul_comm _ _) hm)
  exact ⟨u, hu, huL, hbd, fun F hF hFL =>
    toLp_eq_sub_starProjection hΩ hΦc hu hF huL hFL horth⟩

end Complex
