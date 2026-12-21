import AxlerZhengPaper.Analysis.CutoffProduct
import AxlerZhengPaper.Analysis.IntegralEstimateProof
import AxlerZhengPaper.Analysis.ScaledCutoff

/-!
# Kernel-level tools for the proofs of (6) and (7)

* `kernelRep`: a holomorphic representative of `K_b`, its square integrability, and
  `‖K_b‖² = π⁻¹ ∫_𝔻 e^{−2Q}|K_b|²`.
* `projectionRep`: for `F ∈ L²(𝔻, e^{−2Q})`, a holomorphic representative `h` of `Pω F`, the
  identity `(I − P)F = F − h` almost everywhere (with `P` the projection of the ∂̄ theory), and
  `h(b) = ⟨F, K_b⟩` (in Lean's order, `⟪K_b, F⟫`).
* `laplacian_le_near`, `localMean_scale`: the local mean estimate (C) on the
  disk of radius `δρ(c)/2`, with a constant independent of the centre.
-/

noncomputable section
open MeasureTheory Metric Complex Set Laplacian ChainDist ComplexConjugate
open scoped ContDiff InnerProductSpace

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ}

theorem measurableSet_D : MeasurableSet D := measurableSet_ball

theorem integrableOn_of_memLp_weighted (hQ : ContinuousOn Q D) {g : ℂ → ℂ}
    (hg : MemLp g 2 (weightedMeasure volume D fun z => Real.exp (-(2 * Q z)))) :
    IntegrableOn (fun x => Real.exp (-(2 * Q x)) * ‖g x‖ ^ 2) D := by
  have hac := absolutelyContinuous_weightedMeasure measurableSet_D (aemeasurable_exp_two_mul hQ)
    (fun z _ => Real.exp_pos _)
  exact (memLp_two_weightedMeasure_iff measurableSet_D (aemeasurable_exp_two_mul hQ)
    (fun z _ => Real.exp_pos _) (hg.aestronglyMeasurable.mono_ac hac)).1 hg

/-- PAPER: Main Axler Zheng.tex:32 (the kernel `K_b` and its norm) -/
theorem kernelRep (hQ : ContinuousOn Q D) (b : D) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k D ∧
      (((K Q b : H Q) : Lp ℂ 2 (WeightedArea Q)) : ℂ → ℂ) =ᵐ[WeightedArea Q] k ∧
      MemLp k 2 (weightedMeasure volume D fun z => Real.exp (-(2 * Q z))) ∧
      IntegrableOn (fun x => Real.exp (-(2 * Q x)) * ‖k x‖ ^ 2) D ∧
      ‖K Q b‖ ^ 2 = 1 / Real.pi * ∫ x in D, Real.exp (-(2 * Q x)) * ‖k x‖ ^ 2 := by
  obtain ⟨k, hk, hke⟩ := (K Q b).2
  have hkL : MemLp k 2 (weightedMeasure volume D fun z => Real.exp (-(2 * Q z))) :=
    memLp_weightedArea_iff.1 ((Lp.memLp _).ae_eq hke)
  refine ⟨k, hk, hke, hkL, integrableOn_of_memLp_weighted hQ hkL, ?_⟩
  rw [← norm_sq_weightedArea_eq hQ hke]
  rfl

/-- PAPER: Main Axler Zheng.tex:32-37, 87-96 (`u = (I − P)F`, reproduction at `b`) -/
theorem projectionRep {B : D → ℝ} (hbE : bergmanEvalControl Q B) (hBc : Continuous B)
    (hQ : ContinuousOn Q D) {F : ℂ → ℂ}
    (hFL : MemLp F 2 (weightedMeasure volume D fun z => Real.exp (-(2 * Q z)))) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h D ∧
      MemLp h 2 (weightedMeasure volume D fun z => Real.exp (-(2 * Q z))) ∧
      ((hFL.toLp F - (holomorphicL2 D fun w => 2 * Q w).topologicalClosure.starProjection
          (hFL.toLp F) : Lp ℂ 2 _) : ℂ → ℂ) =ᵐ[volume.restrict D] (fun z => F z - h z) ∧
      ∀ b : D, h b.val = ⟪((K Q b : H Q) : Lp ℂ 2 (WeightedArea Q)),
        (memLp_weightedArea_iff.2 hFL).toLp F⟫_ℂ := by
  have hc : CompleteSpace (H Q) := bergmanCompleteOfLocalBound hbE hBc
  set Fν := (memLp_weightedArea_iff.2 hFL).toLp F with hFν
  set p : H Q := Pω Q Fν with hpdef
  have hp : (p : Lp ℂ 2 (WeightedArea Q)) = (H Q).starProjection Fν := by
    simp [hpdef, Pω, hc]
  obtain ⟨h, hh, hph⟩ := p.2
  have hac := absolutelyContinuous_weightedMeasure measurableSet_D (aemeasurable_exp_two_mul hQ)
    (fun z _ => Real.exp_pos _)
  refine ⟨h, hh, memLp_weightedArea_iff.1 ((Lp.memLp _).ae_eq hph), ?_, fun b => ?_⟩
  · have h1 := starProjection_holomorphicL2_ae_eq_Pω hQ hFL
    filter_upwards [hac.ae_le (Lp.coeFn_sub (hFL.toLp F)
        ((holomorphicL2 D fun w => 2 * Q w).topologicalClosure.starProjection (hFL.toLp F))),
      hac.ae_le hFL.coeFn_toLp, h1, ae_restrict_D_of_ae_weightedArea hQ hph]
      with z e1 e2 e3 e4
    rw [e1, Pi.sub_apply, e2, e3, e4]
  · rw [← bergmanKernelSpec hbE hBc p h hh hph b]
    show ⟪((K Q b : H Q) : Lp ℂ 2 (WeightedArea Q)), (p : Lp ℂ 2 (WeightedArea Q))⟫_ℂ = _
    rw [hp]
    have h0 := (H Q).starProjection_inner_eq_zero Fν _ (K Q b).2
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero] at h0
    exact h0.symm

/-- PAPER: Main Axler Zheng.tex:48-66 (only `ΔQ ≲ t⁻²` on `D_a` is used) -/
theorem laplacian_le_near (hQ : W₀ Q) {ρ : D → ℝ} (hpos : ∀ z, 0 < ρ z) {L : ℝ}
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 ≤ L) (hb : BoundaryZero ρ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hsc : ∀ z : D, c₀ * ρ z ≤ 1 / Real.sqrt (Δ Q z.val)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδL : δ * L ≤ 1 / 2) (c : D) :
    ∀ x ∈ closedBall c.val (δ * ρ c), Δ Q x ≤ 4 / (c₀ ^ 2 * ρ c ^ 2) := by
  intro x hx
  have hxD := closedBall_scale_subset hpos hlip hb hδ hδL c hx
  set x' : D := ⟨x, hxD⟩
  have hx' : ‖x'.val - c.val‖ ≤ δ * ρ c := by
    rw [mem_closedBall, dist_eq_norm] at hx; exact hx
  obtain ⟨h1, -⟩ := scale_comparable hpos hlip hL hδ hδL hx'
  have hΔ := hQ.2.1 x hxD
  have hρx := hpos x'
  have hs := Real.sqrt_pos.2 hΔ
  have h2 : c₀ * ρ x' * Real.sqrt (Δ Q x) ≤ 1 := by
    have := hsc x'
    rwa [le_div_iff₀ hs] at this
  have h3 : (c₀ * ρ x') ^ 2 * Δ Q x ≤ 1 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    rwa [one_pow, mul_pow, Real.sq_sqrt hΔ.le] at this
  have hρc := hpos c
  have h4 : (c₀ * (ρ c / 2)) ^ 2 * Δ Q x ≤ 1 := by
    refine le_trans ?_ h3
    refine mul_le_mul_of_nonneg_right ?_ hΔ.le
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hc₀.le) 2
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- PAPER: Main Axler Zheng.tex:81-86 (the local mean estimate (C) on the disk of radius `δρ(c)/2`)
If `g` is holomorphic on `𝔻` and `|g|² e^{−2Q} ≤ w` on `ball c (δρ(c)/2)` with `w ≥ 0`
integrable on `𝔻`, then `|g(c)|² e^{−2Q(c)} ≤ α ρ(c)⁻² ∫_𝔻 w`, `α = 4 e^{δ²/(2c₀²)}/(π δ²)`. -/
theorem localMean_scale (hQ : W₀ Q) {ρ : D → ℝ} (hpos : ∀ z, 0 < ρ z) {L : ℝ}
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 ≤ L) (hb : BoundaryZero ρ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hsc : ∀ z : D, c₀ * ρ z ≤ 1 / Real.sqrt (Δ Q z.val)) {δ : ℝ}
    (hδ : 0 < δ) (hδL : δ * L ≤ 1 / 2) (c : D) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D)
    {w : ℂ → ℝ} (hw : ∀ x ∈ ball c.val (δ * ρ c / 2), ‖g x‖ ^ 2 * Real.exp (-(2 * Q x)) ≤ w x)
    (hw0 : ∀ x ∈ D, 0 ≤ w x) (hwi : IntegrableOn w D) :
    ‖g c.val‖ ^ 2 * Real.exp (-(2 * Q c.val)) ≤
      4 * Real.exp (δ ^ 2 / (2 * c₀ ^ 2)) / (Real.pi * δ ^ 2) / ρ c ^ 2 * ∫ x in D, w x := by
  have hρc := hpos c
  set s := δ * ρ c / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsub : closedBall c.val s ⊆ closedBall c.val (δ * ρ c) :=
    closedBall_subset_closedBall (by rw [hs]; linarith [mul_pos hδ hρc])
  have hR : closedBall c.val s ⊆ D := hsub.trans (closedBall_scale_subset hpos hlip hb hδ.le hδL c)
  have hA : ∀ x ∈ closedBall c.val s, Δ Q x ≤ 4 / (c₀ ^ 2 * ρ c ^ 2) := fun x hx =>
    laplacian_le_near hQ hpos hlip hL hb hc₀ hsc hδ.le hδL c x (hsub hx)
  have h := sq_mul_exp_le_integral hQ.1 isOpen_D subset_rfl hg hs0 hR (by positivity) hA
    (w := w) (fun x hx => by rw [neg_mul]; exact hw x hx) hw0 hwi
  have hexp : 4 / (c₀ ^ 2 * ρ c ^ 2) * s ^ 2 / 2 = δ ^ 2 / (2 * c₀ ^ 2) := by
    rw [hs]; field_simp; ring
  rw [hexp, neg_mul] at h
  have hI : 0 ≤ ∫ x in D, w x := setIntegral_nonneg measurableSet_D hw0
  rw [show 4 * Real.exp (δ ^ 2 / (2 * c₀ ^ 2)) / (Real.pi * δ ^ 2) / ρ c ^ 2 *
      ∫ x in D, w x = Real.exp (δ ^ 2 / (2 * c₀ ^ 2)) * (∫ x in D, w x) / (Real.pi * s ^ 2) by
      rw [hs]; field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The real-number algebra concluding the decay estimate (taking square roots). -/
theorem decay_algebra {P Hb Eb mb ρa ρb X c₁ c₂ c₃ : ℝ} (hP : 0 ≤ P) (hHb : 0 ≤ Hb)
    (hEb : 0 < Eb) (hρa : 0 < ρa) (hρb : 0 < ρb) (hX : 0 ≤ X) (hc₁ : 0 ≤ c₁)
    (h₁ : P ≤ c₁ / ρa ^ 2 * Hb) (h₂ : Hb ^ 2 * Eb ≤ c₂ / ρb ^ 2 * X ^ 2 * mb)
    (h₃ : mb * Eb ≤ c₃ / ρb ^ 2) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    Real.sqrt (P * Eb) ≤ Real.sqrt (c₁ * Real.sqrt (c₂ * c₃)) / (ρa * ρb) * Real.sqrt X := by
  -- `(Hb Eb)² ≤ c₂ c₃ X² / ρb⁴`
  have hHE : (Hb * Eb) ^ 2 ≤ (Real.sqrt (c₂ * c₃) * X / ρb ^ 2) ^ 2 := by
    calc (Hb * Eb) ^ 2 = Hb ^ 2 * Eb * Eb := by ring
      _ ≤ c₂ / ρb ^ 2 * X ^ 2 * mb * Eb := mul_le_mul_of_nonneg_right h₂ hEb.le
      _ ≤ c₂ / ρb ^ 2 * X ^ 2 * (c₃ / ρb ^ 2) := by
          rw [mul_assoc (c₂ / ρb ^ 2 * X ^ 2)]
          exact mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = (Real.sqrt (c₂ * c₃) * X / ρb ^ 2) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hHE' : Hb * Eb ≤ Real.sqrt (c₂ * c₃) * X / ρb ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hHE
  have hPE : P * Eb ≤ (Real.sqrt (c₁ * Real.sqrt (c₂ * c₃)) / (ρa * ρb) * Real.sqrt X) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hX]
    calc P * Eb ≤ c₁ / ρa ^ 2 * Hb * Eb := mul_le_mul_of_nonneg_right h₁ hEb.le
      _ = c₁ / ρa ^ 2 * (Hb * Eb) := by ring
      _ ≤ c₁ / ρa ^ 2 * (Real.sqrt (c₂ * c₃) * X / ρb ^ 2) :=
          mul_le_mul_of_nonneg_left hHE' (by positivity)
      _ = c₁ * Real.sqrt (c₂ * c₃) / (ρa * ρb) ^ 2 * X := by field_simp
  calc Real.sqrt (P * Eb)
      ≤ Real.sqrt ((Real.sqrt (c₁ * Real.sqrt (c₂ * c₃)) / (ρa * ρb) * Real.sqrt X) ^ 2) :=
        Real.sqrt_le_sqrt hPE
    _ = _ := Real.sqrt_sq (by positivity)

end AxlerZhengPaper.Analysis
