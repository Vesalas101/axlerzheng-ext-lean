module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Osgood's lemma

Continuity and separate complex differentiability imply joint complex
differentiability. The key estimate applies Cauchy's inequality to the
difference of two translated slices on a common circle.
-/

public section

open Filter Topology Metric Set

namespace Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- PAPER: Main Axler Zheng.tex:181-188
For a continuous family of holomorphic functions, the slice derivative
is jointly continuous in the parameter and evaluation point. -/
theorem continuousOn_deriv_snd {X : Type*} [TopologicalSpace X]
    {U : Set (X × ℂ)} (hU : IsOpen U) {f : X → ℂ → F}
    (hc : ContinuousOn (Function.uncurry f) U)
    (hd : ∀ p ∈ U, DifferentiableAt ℂ (f p.1) p.2) :
    ContinuousOn (fun p : X × ℂ => deriv (f p.1) p.2) U := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  let shift (q : X × ℂ) (z : ℂ) := (q.1, q.2 + z)
  let g (q : X × ℂ) (z : ℂ) := f q.1 (q.2 + z)
  have hs : Continuous (Function.uncurry shift) := by
    unfold Function.uncurry shift
    fun_prop
  have h0 : shift p 0 ∈ U := by simpa [shift] using hp
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((show Continuous (shift p) by unfold shift; fun_prop).continuousAt
      (hU.mem_nhds h0))
  have hd' (q : X × ℂ) (z : ℂ) (hz : shift q z ∈ U) :
      DifferentiableAt ℂ (g q) z :=
    ((hd (shift q z) hz).hasDerivAt.comp_const_add q.2 z).differentiableAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := mul_pos (half_pos hε) hr
  have hu : ∀ᶠ q in 𝓝 p, ∀ z ∈ closedBall (0 : ℂ) r,
      shift q z ∈ U ∧ ‖g q z - g p z‖ ≤ ε / 2 * r := by
    apply (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually
    intro z hz
    have hz' : shift p z ∈ U := hball hz
    have h₁ : ContinuousAt (Function.uncurry g) (p, z) :=
      (hc.continuousAt (hU.mem_nhds hz')).comp (f := Function.uncurry shift) (x := (p, z)) hs.continuousAt
    have h₂ : ContinuousAt (fun a : (X × ℂ) × ℂ => g p a.2) (p, z) :=
      (hd' p z hz').continuousAt.comp (f := Prod.snd) (x := (p, z)) continuous_snd.continuousAt
    have hsmall := (h₁.sub h₂).norm.eventually
      (gt_mem_nhds (show ‖g p z - g p z‖ < ε / 2 * r by simpa using he))
    filter_upwards [hs.continuousAt (x := (p, z)) (hU.mem_nhds hz'), hsmall] with a ha hb
    exact ⟨ha, le_of_lt hb⟩
  filter_upwards [hu] with q hq
  have hdiff : DifferentiableOn ℂ (g q - g p) (closedBall 0 r) :=
    fun z hz => ((hd' q z (hq z hz).1).sub (hd' p z (hball hz))).differentiableWithinAt
  have hbound := norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hdiff.diffContOnCl_ball Subset.rfl)
    (fun z hz => (hq z (sphere_subset_closedBall hz)).2)
  rw [deriv_sub (hd' q 0 (hq 0 (mem_closedBall_self hr.le)).1) (hd' p 0 h0),
    mul_div_cancel_right₀ _ hr.ne'] at hbound
  unfold g at hbound
  rw [deriv_comp_const_add, deriv_comp_const_add, add_zero, add_zero] at hbound
  rw [dist_eq_norm]
  exact hbound.trans_lt (half_lt_self hε)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- PAPER: Main Axler Zheng.tex:181-188
The first order change along one coordinate is uniform as its base point
moves continuously. The base point map itself need not be differentiable. -/
theorem hasFDerivAt_slice_increment {X : Type*} [TopologicalSpace X]
    {U : Set (X × ℂ)} (hU : IsOpen U) {f : X → ℂ → F}
    (hc : ContinuousOn (Function.uncurry f) U)
    (hd : ∀ p ∈ U, DifferentiableAt ℂ (f p.1) p.2)
    {g : E → X} {x : E} (hg : ContinuousAt g x) (hx : (g x, (0 : ℂ)) ∈ U)
    (l : E →L[ℂ] ℂ) :
    HasFDerivAt (fun y => f (g y) (l (y - x)) - f (g y) 0)
      (l.smulRight (deriv (f (g x)) 0)) x := by
  let a := deriv (f (g x)) 0
  have hder := (continuousOn_deriv_snd hU hc hd).continuousAt (hU.mem_nhds hx)
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  let δ := ε / (‖l‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hn : U ∩ {p : X × ℂ | ‖deriv (f p.1) p.2 - a‖ < δ} ∈ 𝓝 (g x, (0 : ℂ)) := by
    refine inter_mem (hU.mem_nhds hx) ?_
    filter_upwards [Metric.tendsto_nhds.mp hder.tendsto δ hδ] with p hp
    rwa [dist_eq_norm] at hp
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.mp hv
  have hl : Tendsto (fun y => l (y - x)) (𝓝 x) (𝓝 0) := by
    have h : ContinuousAt (fun y => l (y - x)) x := by fun_prop
    simpa using h.tendsto
  filter_upwards [hg hu, hl (ball_mem_nhds 0 hr)] with y hy hy'
  have hpt (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
      (g y, t) ∈ U ∧ ‖deriv (f (g y)) t - a‖ < δ := huv ⟨hy, hrv ht⟩
  have hmv := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f (g y) t - t • a) (f' := fun t => deriv (f (g y)) t - a)
    (fun t ht => by
      have h := (hd (g y, t) (hpt t ht).1).hasDerivAt.sub ((hasDerivAt_id' t).smul_const a)
      simpa only [one_smul, Pi.sub_def] using h.hasDerivWithinAt (s := ball (0 : ℂ) r))
    (fun t ht => (hpt t ht).2.le) (mem_ball_self hr) hy'
  simp only [sub_self, map_zero, sub_zero, ContinuousLinearMap.smulRight_apply]
  rw [sub_right_comm]
  simp only [zero_smul, sub_zero] at hmv
  refine hmv.trans ?_
  calc
    _ ≤ δ * ((‖l‖ + 1) * ‖y - x‖) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ = _ := by unfold δ; rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : ‖l‖ + 1 ≠ 0)]

/-- PAPER: Main Axler Zheng.tex:181-188
Osgood's lemma along finitely many directions with continuous coordinate
maps reconstructing the identity. This form handles a basis as well as
products without a change of coordinates. -/
theorem osgood_of_sum {ι : Type*} [Fintype ι]
    (v : ι → E) (l : ι → E →L[ℂ] ℂ) (hsum : ∀ y : E, ∑ i, l i y • v i = y)
    {U : Set E} (hU : IsOpen U) {f : E → F} (hc : ContinuousOn f U)
    (hd : ∀ (i : ι) (a : E), DifferentiableOn ℂ (fun z : ℂ => f (a + z • v i))
      {z | a + z • v i ∈ U}) :
    DifferentiableOn ℂ f U := by
  classical
  intro x hx
  let base (s : Finset ι) (y : E) := x + ∑ i ∈ s, l i (y - x) • v i
  have step (s : Finset ι) : DifferentiableAt ℂ (fun y => f (base s y)) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [base, Finset.sum_empty, add_zero]
      exact differentiableAt_const _
    | @insert i s hi ih =>
      let shift (p : E × ℂ) := p.1 + p.2 • v i
      let V := shift ⁻¹' U
      have hs : Continuous shift := by unfold shift; fun_prop
      have ho : IsOpen V := hU.preimage hs
      let g (a : E) (z : ℂ) := f (a + z • v i)
      have hg : ContinuousOn (Function.uncurry g) V :=
        hc.comp hs.continuousOn (mapsTo_preimage _ _)
      have hgd (p : E × ℂ) (hp : p ∈ V) : DifferentiableAt ℂ (g p.1) p.2 := by
        have hopen : IsOpen {z : ℂ | p.1 + z • v i ∈ U} :=
          hU.preimage (by fun_prop : Continuous (fun z : ℂ => p.1 + z • v i))
        exact (hd i p.1).differentiableAt (hopen.mem_nhds hp)
      have hb : ContinuousAt (base s) x := by unfold base; fun_prop
      have hv : (base s x, (0 : ℂ)) ∈ V := by simp [V, shift, base, hx]
      have hinc := hasFDerivAt_slice_increment ho hg hgd hb hv (l i)
      have he : (fun y => f (base (insert i s) y)) =
          fun y => g (base s y) (l i (y - x)) - g (base s y) 0 + f (base s y) := by
        funext y
        simp only [g, zero_smul, add_zero, sub_add_cancel, base, Finset.sum_insert hi]
        rw [add_comm (l i (y - x) • v i), add_assoc]
      rw [he]
      exact hinc.differentiableAt.add ih
  have hfull : (fun y => f (base Finset.univ y)) = f := by
    funext y
    unfold base
    rw [hsum, add_comm, sub_add_cancel]
  have h := step Finset.univ
  rw [hfull] at h
  exact h.differentiableWithinAt

/-- PAPER: Main Axler Zheng.tex:181-188
Osgood's lemma in a finite-dimensional complex normed space with any
chosen basis. Each affine coordinate line is restricted to the open set. -/
theorem osgood_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E)
    {U : Set E} (hU : IsOpen U) {f : E → F} (hc : ContinuousOn f U)
    (hd : ∀ (i : ι) (a : E), DifferentiableOn ℂ (fun z : ℂ => f (a + z • b i))
      {z | a + z • b i ∈ U}) :
    DifferentiableOn ℂ f U := by
  let _ : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  exact osgood_of_sum b (fun i => (b.coord i).toContinuousLinearMap)
    (fun y => b.sum_repr y) hU hc hd

/-- PAPER: Main Axler Zheng.tex:181-188
Osgood's lemma on an open subset of ℂⁿ. Each slice varies exactly one
coordinate, keeping all other coordinates fixed. -/
theorem osgood {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℂ)} (hU : IsOpen U) {f : (ι → ℂ) → F} (hc : ContinuousOn f U)
    (hd : ∀ (i : ι) (a : ι → ℂ), DifferentiableOn ℂ (fun z => f (Function.update a i z))
      {z | Function.update a i z ∈ U}) :
    DifferentiableOn ℂ f U := by
  refine osgood_of_sum (fun i => Pi.single i (1 : ℂ))
    (fun i => ContinuousLinearMap.proj i) ?_ hU hc ?_
  · intro y
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  · intro i a
    have he (z : ℂ) : a + z • Pi.single i (1 : ℂ) = Function.update a i (a i + z) := by
      ext j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    simp_rw [he]
    exact (hd i a).comp (differentiableOn_const _ |>.add differentiableOn_id)
      (fun _ h => h)

/-- PAPER: Main Axler Zheng.tex:181-188
Two-variable Osgood lemma for the conjugated kernel in Lemma A.
The open set need not be a product. -/
theorem osgood_prod {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {f : ℂ × ℂ → F} (hc : ContinuousOn f U)
    (h₁ : ∀ w, DifferentiableOn ℂ (fun z => f (z, w)) {z | (z, w) ∈ U})
    (h₂ : ∀ z, DifferentiableOn ℂ (fun w => f (z, w)) {w | (z, w) ∈ U}) :
    DifferentiableOn ℂ f U := by
  let v : Bool → ℂ × ℂ := fun i => if i then (1, 0) else (0, 1)
  let l : Bool → (ℂ × ℂ) →L[ℂ] ℂ := fun i =>
    if i then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ
  refine osgood_of_sum v l ?_ hU hc ?_
  · intro y
    ext <;> simp [v, l]
  · rintro i ⟨x, y⟩
    cases i
    · have he (t : ℂ) : (x, y) + t • v false = (x, y + t) := by
        ext <;> simp [v]
      simp_rw [he]
      exact (h₂ x).comp ((differentiableOn_const y).add differentiableOn_id) (fun _ h => h)
    · have he (t : ℂ) : (x, y) + t • v true = (x + t, y) := by
        ext <;> simp [v]
      simp_rw [he]
      exact (h₁ y).comp ((differentiableOn_const x).add differentiableOn_id) (fun _ h => h)

end Complex
