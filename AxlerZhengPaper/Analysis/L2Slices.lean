import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Square-integrable families of L² functions -/

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ENNReal Classical

namespace AxlerZhengPaper.Analysis

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

/-- PAPER: Main Axler Zheng.tex:493-517. The square of the L² norm. -/
theorem lintegral_enorm_sq_L2 {E : Type*} [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ‖f‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable f)
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two, ← Lp.enorm_def] using h.symm

/-- PAPER: Main Axler Zheng.tex:493-517. The square-integrability criterion. -/
theorem memLp_two_of_lintegral_sq {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hf]
  simpa using h

/-- PAPER: Main Axler Zheng.tex:493-517. A jointly measurable representative
with finite slice norms defines a strongly measurable L²-valued map. -/
theorem stronglyMeasurable_L2_slices [SFinite ν] [SeparableSpace (Lp ℂ 2 ν)]
    {F : X → Y → ℂ} (hm : Measurable (Function.uncurry F))
    (g : X → Lp ℂ 2 ν) (hg : ∀ x, ⇑(g x) =ᵐ[ν] F x) : StronglyMeasurable g := by
  let _ := borel (Lp ℂ 2 ν)
  have _ : BorelSpace (Lp ℂ 2 ν) := ⟨rfl⟩
  have hd (v : Lp ℂ 2 ν) : Measurable (fun x => dist (g x) v) := by
    let m := Lp.aestronglyMeasurable v
    have he : (fun x => dist (g x) v) = fun x =>
        Real.sqrt (∫⁻ y, ‖F x y - m.mk v y‖ₑ ^ 2 ∂ν).toReal := by
      funext x
      have he' : ∫⁻ y, ‖F x y - m.mk v y‖ₑ ^ 2 ∂ν = ‖g x - v‖ₑ ^ 2 := by
        rw [← lintegral_enorm_sq_L2]
        apply lintegral_congr_ae
        filter_upwards [hg x, m.ae_eq_mk, Lp.coeFn_sub (g x) v] with y hy hy' h
        simp only [h, Pi.sub_apply, hy, hy']
      rw [he', ENNReal.toReal_pow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
    rw [he]
    exact (Measurable.lintegral_prod_right
      ((hm.sub (m.measurable_mk.comp measurable_snd)).enorm.pow_const (2 : ℕ))).ennreal_toReal.sqrt
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  choose r hr hsub using fun x : s => Metric.isOpen_iff.mp hs x.val x.property
  obtain ⟨t, ht, he⟩ := isOpen_iUnion_countable (fun x : s => Metric.ball x.val (r x))
    (fun _ => Metric.isOpen_ball)
  have he' : (⋃ x : s, Metric.ball x.val (r x)) = s := by
    refine Set.Subset.antisymm (Set.iUnion_subset hsub) fun x hx => ?_
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩
  rw [← he', ← he, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion ht fun x _ => measurableSet_lt (hd x.val) measurable_const

/-- PAPER: Main Axler Zheng.tex:493-517. Realize a square-integrable function
on a product in L²(X, L²(Y)), retaining the slice formula almost everywhere. -/
theorem exists_L2_slices [SFinite ν] [SeparableSpace (Lp ℂ 2 ν)]
    {F : X → Y → ℂ} (hm : Measurable (Function.uncurry F))
    (h : (∫⁻ x, ∫⁻ y, ‖F x y‖ₑ ^ 2 ∂ν ∂μ) < ⊤) :
    ∃ g : Lp (Lp ℂ 2 ν) 2 μ, (∀ᵐ x ∂μ, ⇑(g x) =ᵐ[ν] F x) ∧
      ‖g‖ₑ ^ 2 = ∫⁻ x, ∫⁻ y, ‖F x y‖ₑ ^ 2 ∂ν ∂μ := by
  let s := {x | (∫⁻ y, ‖F x y‖ₑ ^ 2 ∂ν) < ⊤}
  have ms : MeasurableSet s :=
    measurableSet_lt (Measurable.lintegral_prod_right (hm.enorm.pow_const (2 : ℕ))) measurable_const
  have hs : ∀ᵐ x ∂μ, x ∈ s :=
    ae_lt_top (Measurable.lintegral_prod_right (hm.enorm.pow_const (2 : ℕ))) h.ne
  let G := s.indicator F
  have mg : Measurable (Function.uncurry G) := by
    have he : Function.uncurry G = (Prod.fst ⁻¹' s).indicator (Function.uncurry F) := by
      funext p
      by_cases hp : p.1 ∈ s <;> simp [G, Function.uncurry, hp]
    rw [he]
    exact hm.indicator (measurable_fst ms)
  have ml (x) : MemLp (G x) 2 ν := by
    by_cases hx : x ∈ s
    · rw [show G x = F x from Set.indicator_of_mem hx _]
      exact memLp_two_of_lintegral_sq
        (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hx
    · rw [show G x = 0 from Set.indicator_of_notMem hx _]
      exact MemLp.zero
  let g := fun x => (ml x).toLp (G x)
  have gm := stronglyMeasurable_L2_slices mg g (fun x => (ml x).coeFn_toLp)
  have hg : ∀ᵐ x ∂μ, ⇑(g x) =ᵐ[ν] F x := by
    filter_upwards [hs] with x hx
    exact (ml x).coeFn_toLp.trans (EventuallyEq.of_eq (Set.indicator_of_mem hx F))
  have eq : (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ) = ∫⁻ x, ∫⁻ y, ‖F x y‖ₑ ^ 2 ∂ν ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hg] with x hx
    rw [← lintegral_enorm_sq_L2]
    exact lintegral_congr_ae (hx.mono fun _ hy => by simp only [hy])
  have gl := memLp_two_of_lintegral_sq gm.aestronglyMeasurable (eq.trans_lt h)
  refine ⟨gl.toLp g, ?_, ?_⟩
  · filter_upwards [gl.coeFn_toLp, hg] with x hx hx'
    rwa [hx]
  · rw [← lintegral_enorm_sq_L2, ← eq]
    exact lintegral_congr_ae (gl.coeFn_toLp.mono fun _ hx => by simp only [hx])

#print axioms lintegral_enorm_sq_L2
#print axioms memLp_two_of_lintegral_sq
#print axioms stronglyMeasurable_L2_slices
#print axioms exists_L2_slices

end AxlerZhengPaper.Analysis
