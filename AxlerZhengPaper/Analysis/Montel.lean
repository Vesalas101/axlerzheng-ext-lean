module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import AxlerZhengPaper.Analysis.Osgood

/-!
# Montel's theorem

A locally bounded family of holomorphic functions on an open subset of a
complex normed space is equicontinuous. The key estimate is the Schwarz
lemma, which bounds the oscillation of a bounded holomorphic function on a
ball linearly in the distance to the centre. The Arzelà–Ascoli theorem in
the compact-open topology, which is first countable on a σ-compact locally
compact space, then extracts a locally uniformly convergent subsequence.
Its limit is holomorphic by the one-variable Weierstrass theorem on each
coordinate line together with Osgood's lemma.
-/

public section

open Filter Topology Metric Set Uniformity

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- PAPER: Main Axler Zheng.tex:188-190
Cauchy-type Lipschitz estimate at the centre of a ball: a holomorphic
function bounded by `M` on `ball x r` satisfies
`dist (f y) (f x) ≤ 2 * M / r * dist y x` on that ball. -/
theorem dist_le_of_norm_le_of_differentiableOn_ball {f : E → F} {x y : E} {r M : ℝ}
    (hd : DifferentiableOn ℂ f (ball x r)) (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ M)
    (hy : y ∈ ball x r) :
    dist (f y) (f x) ≤ 2 * M / r * dist y x := by
  have hx : x ∈ ball x r := mem_ball_self (nonempty_ball.mp ⟨y, hy⟩)
  refine dist_le_div_mul_dist_of_mapsTo_ball hd (fun z hz => ?_) hy
  rw [mem_closedBall, dist_eq_norm]
  calc ‖f z - f x‖ ≤ ‖f z‖ + ‖f x‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hb z hz) (hb x hx)
    _ = 2 * M := by ring

/-- PAPER: Main Axler Zheng.tex:188-190
A family of holomorphic functions that is uniformly bounded near `x`
is equicontinuous at `x`. -/
theorem equicontinuousAt_of_eventually_norm_le {ι : Type*} {f : ι → E → F} {x : E}
    {U : Set E} (hU : U ∈ 𝓝 x) (hd : ∀ i, DifferentiableOn ℂ (f i) U) {M : ℝ}
    (hb : ∀ᶠ y in 𝓝 x, ∀ i, ‖f i y‖ ≤ M) :
    EquicontinuousAt f x := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hb)
  refine equicontinuousAt_of_continuity_modulus (fun y => 2 * M / r * dist y x) ?_ f ?_
  · simpa using ((continuous_id.dist (continuous_const (y := x))).tendsto x).const_mul
      (2 * M / r)
  · filter_upwards [ball_mem_nhds x hr] with y hy i
    rw [dist_comm]
    exact dist_le_of_norm_le_of_differentiableOn_ball
      ((hd i).mono fun z hz => (hrU hz).1) (fun z hz => (hrU hz).2 i) hy

/-- PAPER: Main Axler Zheng.tex:188-190
A locally bounded family of holomorphic functions on an open set is
equicontinuous on that set. -/
theorem equicontinuousOn_of_locallyBounded {ι : Type*} {f : ι → E → F} {U : Set E}
    (hU : IsOpen U) (hd : ∀ i, DifferentiableOn ℂ (f i) U)
    (hb : ∀ x ∈ U, ∃ M, ∀ᶠ y in 𝓝 x, ∀ i, ‖f i y‖ ≤ M) :
    EquicontinuousOn f U := fun x hx =>
  let ⟨_, hM⟩ := hb x hx
  (equicontinuousAt_of_eventually_norm_le (hU.mem_nhds hx) hd hM).equicontinuousWithinAt U

end Complex

/-- PAPER: Main Axler Zheng.tex:190-192
Sequential Arzelà–Ascoli theorem: on a weakly locally compact σ-compact
space, an equicontinuous sequence of continuous maps with pointwise
relatively compact orbits has a subsequence converging in the compact-open
topology, that is, locally uniformly. -/
theorem ContinuousMap.exists_subseq_tendsto_of_equicontinuous
    {X α : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]
    [UniformSpace α] [T2Space α] [IsCountablyGenerated (𝓤 α)]
    {f : ℕ → C(X, α)} (heq : Equicontinuous fun n => ⇑(f n))
    (hpt : ∀ x, ∃ Q, IsCompact Q ∧ ∀ n, f n x ∈ Q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : C(X, α), Tendsto (f ∘ φ) atTop (𝓝 g) := by
  have hemb : IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set X | IsCompact K} ∘ (DFunLike.coe : C(X, α) → X → α)) :=
    ⟨isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
      rw [show (UniformOnFun.ofFun {K : Set X | IsCompact K} ∘
          (DFunLike.coe : C(X, α) → X → α)) = toUniformOnFunIsCompact from rfl,
        range_toUniformOnFunIsCompact]
      exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith⟩
  have hc := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK => hK) hemb
    (s := range f) (fun K _ => by
      have he : ((DFunLike.coe : C(X, α) → X → α) ∘ ((↑) : range f → C(X, α))) =
          (fun n => ⇑(f n)) ∘ fun i : range f => i.2.choose := by
        funext i
        simp only [Function.comp_apply, i.2.choose_spec]
      rw [he]
      have : Equicontinuous ((fun n => ⇑(f n)) ∘ fun i : range f => i.2.choose) :=
        fun x => (heq x).comp _
      exact this.equicontinuousOn K)
    (fun K _ x _ => by
      obtain ⟨Q, hQ, hfQ⟩ := hpt x
      exact ⟨Q, hQ, by rintro _ ⟨n, rfl⟩; exact hfQ n⟩)
  obtain ⟨g, -, φ, hφ, hlim⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  exact ⟨φ, hφ, g, hlim⟩

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- PAPER: Main Axler Zheng.tex:190-192
Montel's theorem, extraction step: a locally bounded sequence of
holomorphic functions on an open subset of a finite-dimensional complex
normed space, with values in a proper space, has a locally uniformly
convergent subsequence. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_locallyBounded
    [FiniteDimensional ℂ E] [ProperSpace F] {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → F} (hd : ∀ n, DifferentiableOn ℂ (f n) U)
    (hb : ∀ x ∈ U, ∃ M, ∀ᶠ y in 𝓝 x, ∀ n, ‖f n y‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : E → F,
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let fc : ℕ → C(U, F) := fun n => ⟨U.domRestrict (f n), (hd n).continuousOn.domRestrict⟩
  have heq : Equicontinuous fun n => ⇑(fc n) :=
    (equicontinuous_restrict_iff _).mpr (equicontinuousOn_of_locallyBounded hU hd hb)
  obtain ⟨φ, hφ, g, hlim⟩ := ContinuousMap.exists_subseq_tendsto_of_equicontinuous heq
    fun x => by
      obtain ⟨M, hM⟩ := hb x x.2
      exact ⟨closedBall 0 M, isCompact_closedBall 0 M, fun n => by
        simpa [fc] using hM.self_of_nhds n⟩
  refine ⟨φ, hφ, fun x => if hx : x ∈ U then g ⟨x, hx⟩ else 0, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have hg : ((fun x => if hx : x ∈ U then g ⟨x, hx⟩ else 0) ∘ ((↑) : U → E)) = ⇑g := by
    funext x
    simp
  rw [hg]
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim

/-- PAPER: Main Axler Zheng.tex:188-192
Weierstrass theorem in finitely many variables: a locally uniform limit of
holomorphic functions on an open subset of a finite-dimensional complex
normed space is holomorphic. Restrict to coordinate lines, apply the
one-variable theorem, and conclude by Osgood's lemma. -/
theorem _root_.TendstoLocallyUniformlyOn.differentiableOn_of_finiteDimensional
    [FiniteDimensional ℂ E] [CompleteSpace F] {ι : Type*} {p : Filter ι} [p.NeBot]
    {U : Set E} (hU : IsOpen U) {f : ι → E → F} {g : E → F}
    (hf : TendstoLocallyUniformlyOn f g p U) (hd : ∀ i, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ g U := by
  let b := Module.finBasis ℂ E
  refine osgood_basis b hU
    (hf.continuousOn (Frequently.of_forall fun i => (hd i).continuousOn)) fun j a => ?_
  let ℓ : ℂ → E := fun z => a + z • b j
  have hℓ : Continuous ℓ := by fun_prop
  have hS : IsOpen (ℓ ⁻¹' U) := hU.preimage hℓ
  exact (hf.comp ℓ (mapsTo_preimage ℓ U) hℓ.continuousOn).differentiableOn
    (Eventually.of_forall fun i => (hd i).comp
      ((differentiableOn_const a).add (differentiableOn_id.smul_const (b j)))
      (mapsTo_preimage ℓ U)) hS

/-- PAPER: Main Axler Zheng.tex:188-192
**Montel's theorem** in several complex variables: a locally bounded
sequence of holomorphic functions on an open subset of a finite-dimensional
complex normed space, with values in a proper complex normed space, has a
subsequence converging locally uniformly to a holomorphic function. -/
theorem montel [FiniteDimensional ℂ E] [ProperSpace F] {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → F} (hd : ∀ n, DifferentiableOn ℂ (f n) U)
    (hb : ∀ x ∈ U, ∃ M, ∀ᶠ y in 𝓝 x, ∀ n, ‖f n y‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : E → F, DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U := by
  obtain ⟨φ, hφ, g, hg⟩ := exists_subseq_tendstoLocallyUniformlyOn_of_locallyBounded hU hd hb
  exact ⟨φ, hφ, g, hg.differentiableOn_of_finiteDimensional hU fun n => hd (φ n), hg⟩

/-- PAPER: Main Axler Zheng.tex:188-192
**Montel's theorem**, with local boundedness stated as uniform boundedness
on every compact subset of the open set. -/
theorem montel_of_isCompact [FiniteDimensional ℂ E] [ProperSpace F] {U : Set E}
    (hU : IsOpen U) {f : ℕ → E → F} (hd : ∀ n, DifferentiableOn ℂ (f n) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∃ M, ∀ n, ∀ y ∈ K, ‖f n y‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : E → F, DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  refine montel hU hd fun x hx => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨M, hM⟩ := hb (closedBall x (ε / 2))
    ((closedBall_subset_ball (half_lt_self hε)).trans hεU) (isCompact_closedBall x _)
  exact ⟨M, Filter.mem_of_superset (closedBall_mem_nhds x (half_pos hε))
    fun y hy n => hM n y hy⟩

end Complex
