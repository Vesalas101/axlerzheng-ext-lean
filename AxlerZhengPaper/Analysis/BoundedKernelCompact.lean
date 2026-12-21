import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Compact integral operators with bounded kernels

For a finite measure and separable L², weak subsequences converge against every
kernel row. Dominated convergence then gives norm convergence of the outputs.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: Use sequential Banach–Alaoglu and Riesz representation to select
a weakly convergent subsequence in the closed unit ball.
TEXLINE: Main Axler Zheng.tex:409 -/
theorem weakBallSubsequence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (f : ℕ → E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ g : E, ‖g‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ u : E, Tendsto (fun n => inner ℂ u (f (φ n))) atTop (𝓝 (inner ℂ u g)) := by
  let J := InnerProductSpace.toDual ℂ E
  let v : ℕ → WeakDual ℂ E := fun n => StrongDual.toWeakDual (J (f n))
  have hv : ∀ n, WeakDual.toStrongDual (v n) ∈ Metric.closedBall 0 1 := by
    intro n
    change J (f n) ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, J.norm_map]
    exact hf n
  obtain ⟨l, hl, φ, hφ, ht⟩ :=
    WeakDual.isSeqCompact_closedBall ℂ E 0 1 (x := v) hv
  let g := J.symm (WeakDual.toStrongDual l)
  refine ⟨g, ?_, φ, hφ, ?_⟩
  · change WeakDual.toStrongDual l ∈ Metric.closedBall 0 1 at hl
    rwa [show ‖g‖ = ‖WeakDual.toStrongDual l‖ from J.symm.norm_map _,
      ← dist_zero_right, ← Metric.mem_closedBall]
  · intro u
    have he : Tendsto (fun n => inner ℂ (f (φ n)) u) atTop (𝓝 (inner ℂ g u)) := by
      rw [show inner ℂ g u = l u from InnerProductSpace.toDual_symm_apply]
      exact ((WeakDual.eval_continuous u).tendsto l).comp ht
    simpa only [Function.comp_def, inner_conj_symm] using
      (Complex.continuous_conj.tendsto _).comp he

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- INTERNAL: Dominated convergence for a uniformly bounded field of rows
applied to a weakly converging sequence in the unit ball.
TEXLINE: Main Axler Zheng.tex:409 -/
theorem kernelPairingLimit (u : X → E) {C : ℝ} (hu : ∀ x, ‖u x‖ ≤ C)
    (A : E →L[ℂ] Lp ℂ 2 μ) (ha : ∀ f, ⇑(A f) =ᵐ[μ] fun x => inner ℂ (u x) f)
    (f : ℕ → E) (g : E) (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hw : ∀ v : E, Tendsto (fun n => inner ℂ v (f n)) atTop (𝓝 (inner ℂ v g))) :
    Tendsto (fun n => A (f n)) atTop (𝓝 (A g)) := by
  let d := fun n => A (f n - g)
  have hd (n) : ⇑(d n) =ᵐ[μ] fun x => inner ℂ (u x) (f n - g) := ha _
  have hlim : Tendsto (fun n => inner ℂ (d n) (d n)) atTop (𝓝 0) := by
    simp only [L2.inner_def]
    rw [← integral_zero X ℂ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (C * 2) ^ 2)
      (fun n => (L2.integrable_inner (𝕜 := ℂ) (d n) (d n)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [hd n] with x hx
      have hb : ‖d n x‖ ≤ C * 2 := by
        rw [hx]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul (hu x)
          ((norm_sub_le _ _).trans (by linarith [hf n])) (norm_nonneg _)
          ((norm_nonneg _).trans (hu x)))
      rw [sq]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul hb hb (norm_nonneg _) ((norm_nonneg _).trans hb))
    · filter_upwards [ae_all_iff.mpr hd] with x hx
      have ht : Tendsto (fun n => d n x) atTop (𝓝 0) := by
        simp only [hx, inner_sub_right]
        simpa only [sub_self] using (hw (u x)).sub (tendsto_const_nhds (x := inner ℂ (u x) g))
      simpa only [inner_zero_left] using ht.inner (𝕜 := ℂ) ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_zero, Real.sqrt_zero,
    d, map_sub, dist_eq_norm] using hlim.norm.sqrt

/-- INTERNAL: Compactness of a measurable family of uniformly bounded row
functionals on a separable Hilbert space over a finite measure space.
TEXLINE: Main Axler Zheng.tex:400-410 -/
theorem kernelPairingOperator [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : X → E) {C : ℝ} (hu : ∀ x, ‖u x‖ ≤ C)
    (hm : ∀ f, AEStronglyMeasurable (fun x => inner ℂ (u x) f) μ) :
    ∃ A : E →L[ℂ] Lp ℂ 2 μ, IsCompactOperator A ∧
      ∀ f, ⇑(A f) =ᵐ[μ] fun x => inner ℂ (u x) f := by
  have hb (f : E) (x : X) : ‖inner ℂ (u x) f‖ ≤ C * ‖f‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu x) (norm_nonneg _))
  have hl (f : E) : MemLp (fun x => inner ℂ (u x) f) 2 μ :=
    MemLp.of_bound (hm f) _ (Eventually.of_forall (hb f))
  let B : E →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (hl f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hl (f + g)).coeFn_toLp, Lp.coeFn_add ((hl f).toLp _) ((hl g).toLp _),
          (hl f).coeFn_toLp, (hl g).coeFn_toLp] with x hx hy hz hw
        rw [hx, hy, Pi.add_apply, hz, hw, inner_add_right]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(hl (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hl f).toLp _),
          (hl f).coeFn_toLp] with x hx hy hz
        rw [hx, RingHom.id_apply, hy, Pi.smul_apply, hz, inner_smul_right, smul_eq_mul] }
  let b := (memLp_const (μ := μ) (p := 2) C).toLp _
  have hB : ∀ f, ‖B f‖ ≤ ‖b‖ * ‖f‖ := by
    intro f
    rw [mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ x ∂μ, ‖(hl f).toLp _ x‖ ≤ ‖f‖ * ‖b x‖
    filter_upwards [(hl f).coeFn_toLp, (memLp_const (μ := μ) (p := 2) C).coeFn_toLp]
      with x hx hy
    rw [hx, show b x = C from hy, mul_comm]
    exact (hb f x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  let A := B.mkContinuous ‖b‖ hB
  have ha : ∀ f, ⇑(A f) =ᵐ[μ] fun x => inner ℂ (u x) f := fun f => (hl f).coeFn_toLp
  refine ⟨A, ?_, ha⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact A.toLinearMap zero_lt_one).mpr
  refine ⟨A '' Metric.closedBall 0 1, IsSeqCompact.isCompact ?_, Set.Subset.rfl⟩
  intro y hy
  choose f hf hfy using hy
  simp only [Metric.mem_closedBall, dist_zero_right] at hf
  obtain ⟨g, hg, φ, hφ, hw⟩ := weakBallSubsequence f hf
  refine ⟨A g, ⟨g, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩, φ, hφ, ?_⟩
  rw [show y = fun n => A (f n) from (funext hfy).symm]
  exact kernelPairingLimit u hu A ha (f ∘ φ) g (fun n => hf _) hg hw

/-- PAPER: Main Axler Zheng.tex:400-410
A bounded measurable kernel on a finite measure space with separable L²
represents a compact operator, with absolutely convergent row integrals. -/
theorem boundedKernelL2Compact [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (F : X → X → ℂ) (hm : Measurable (Function.uncurry F))
    (hb : ∃ M : ℝ, ∀ z w, ‖F z w‖ ≤ M) :
    ∃ A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsCompactOperator A ∧
      ∀ f : Lp ℂ 2 μ, ∀ᵐ z ∂μ, Integrable (fun w => F z w * f w) μ ∧
        A f z = ∫ w, F z w * f w ∂μ := by
  obtain ⟨M, hM⟩ := hb
  have hr (z : X) : MemLp (fun w => conj (F z w)) 2 μ := by
    have hz : Measurable (F z) := hm.comp (measurable_const.prodMk measurable_id)
    apply MemLp.of_bound (Complex.continuous_conj.measurable.comp hz).aestronglyMeasurable M
    exact Eventually.of_forall fun w => by rw [Function.comp_apply, Complex.norm_conj]; exact hM z w
  let u := fun z => (hr z).toLp _
  have hu (z : X) : ‖u z‖ ≤ ‖(memLp_const (μ := μ) (p := 2) M).toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hr z).coeFn_toLp, (memLp_const (μ := μ) (p := 2) M).coeFn_toLp]
      with w hw hw'
    rw [show u z w = conj (F z w) from hw, hw', Complex.norm_conj]
    exact (hM z w).trans (le_abs_self _)
  have he (f : Lp ℂ 2 μ) (z : X) :
      (fun w => inner ℂ (u z w) (f w)) =ᵐ[μ] fun w => F z w * f w := by
    filter_upwards [(hr z).coeFn_toLp] with w hw
    rw [show u z w = conj (F z w) from hw, RCLike.inner_apply', starRingEnd_self_apply]
  have hi (f : Lp ℂ 2 μ) (z : X) :
      inner ℂ (u z) f = ∫ w, F z w * f w ∂μ := integral_congr_ae (he f z)
  have hmeas (f : Lp ℂ 2 μ) : AEStronglyMeasurable (fun z => inner ℂ (u z) f) μ := by
    simp only [hi]
    have hp : AEMeasurable (fun p : X × X => F p.1 p.2 * f p.2) (μ.prod μ) :=
      hm.aemeasurable.mul (Lp.aestronglyMeasurable f).aemeasurable.comp_snd
    exact hp.aestronglyMeasurable.integral_prod_right'
  obtain ⟨A, hA, ha⟩ := kernelPairingOperator u hu hmeas
  refine ⟨A, hA, fun f => ?_⟩
  filter_upwards [ha f] with z hz
  exact ⟨(L2.integrable_inner (𝕜 := ℂ) (u z) f).congr (he f z), hz.trans (hi f z)⟩

end AxlerZhengPaper.Analysis
