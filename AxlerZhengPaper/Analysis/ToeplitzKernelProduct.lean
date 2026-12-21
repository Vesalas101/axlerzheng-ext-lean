import AxlerZhengPaper.Analysis.SchurComposition
import AxlerZhengPaper.Analysis.BergmanPointwiseBound

/-! # Pointwise operator kernel identities for Lemma B -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal ComplexConjugate Classical

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:115-118,266-275
Choose an everywhere bounded measurable representative of a symbol. -/
theorem boundedSymbolRep (φ : Lp ℂ ∞ dA) :
    ∃ p : ℂ → ℂ, Measurable p ∧ (∀ x, ‖p x‖ ≤ ‖φ‖) ∧ ⇑φ =ᵐ[dA] p := by
  have hm := (Lp.stronglyMeasurable φ).measurable
  refine ⟨fun x => if ‖φ x‖ ≤ ‖φ‖ then φ x else 0,
    Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const, ?_, ?_⟩
  · intro x
    dsimp only
    split
    · assumption
    · simp
  · filter_upwards [enorm_ae_le_eLpNormEssSup φ dA] with x hx
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable φ), ← Lp.enorm_def,
      ← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hx
    exact (ite_eq_left hx).symm

/-- PAPER: Main Axler Zheng.tex:32-37,266-275
The chosen multiplication operator acts by the symbol almost everywhere.
Only absolute continuity of weighted area is needed. -/
theorem multiplicationSpec (Q : ℂ → ℝ) (φ : Lp ℂ ∞ dA) (f : Lp ℂ 2 (WeightedArea Q)) :
    ⇑(multiplication Q φ f) =ᵐ[WeightedArea Q] fun x => φ x * f x := by
  obtain ⟨p, _, hp, he⟩ := boundedSymbolRep φ
  have hae : ⇑φ =ᵐ[WeightedArea Q] p := (withDensity_absolutelyContinuous _ _).ae_le he
  have hb (g : Lp ℂ 2 (WeightedArea Q)) :
      ∀ᵐ x ∂WeightedArea Q, ‖φ x * g x‖ ≤ ‖φ‖ * ‖g x‖ := by
    filter_upwards [hae] with x hx
    rw [norm_mul, hx]
    exact mul_le_mul_of_nonneg_right (hp x) (norm_nonneg _)
  have hm (g : Lp ℂ 2 (WeightedArea Q)) :
      MemLp (fun x => φ x * g x) 2 (WeightedArea Q) :=
    (Lp.memLp g).of_le_mul
      (((Lp.stronglyMeasurable φ).mul (Lp.stronglyMeasurable g)).aestronglyMeasurable)
      (hb g)
  let M : Lp ℂ 2 (WeightedArea Q) →ₗ[ℂ] Lp ℂ 2 (WeightedArea Q) :=
    { toFun := fun g => (hm g).toLp _
      map_add' := by
        intro g h
        apply Lp.ext
        filter_upwards [(hm (g + h)).coeFn_toLp, Lp.coeFn_add g h,
          Lp.coeFn_add ((hm g).toLp _) ((hm h).toLp _), (hm g).coeFn_toLp,
          (hm h).coeFn_toLp] with x hx ha he' hg hh
        rw [hx, ha, he', Pi.add_apply, Pi.add_apply, hg, hh, mul_add]
      map_smul' := by
        intro c g
        apply Lp.ext
        filter_upwards [(hm (c • g)).coeFn_toLp, Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((hm g).toLp _), (hm g).coeFn_toLp] with x hx ha he' hg
        rw [hx, ha, RingHom.id_apply, he', Pi.smul_apply, Pi.smul_apply, hg,
          smul_eq_mul, smul_eq_mul, mul_left_comm] }
  have hM : ∀ g, ‖M g‖ ≤ ‖φ‖ * ‖g‖ := by
    intro g
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(hm g).coeFn_toLp, hb g] with x hx h
    change ‖(hm g).toLp _ x‖ ≤ _
    rwa [hx]
  unfold multiplication
  exact Classical.epsilon_spec (p := fun N : Lp ℂ 2 (WeightedArea Q) →L[ℂ] Lp ℂ 2 (WeightedArea Q) =>
    ∀ g, ⇑(N g) =ᵐ[WeightedArea Q] fun x => φ x * g x)
    ⟨M.mkContinuous ‖φ‖ hM, fun g => (hm g).coeFn_toLp⟩ f

/-- PAPER: Main Axler Zheng.tex:266-275,301-314
Move the weighted L² pairing to the disk with normalized area. -/
theorem diskInnerIntegral {Q : ℂ → ℝ} (hQ : W₀ Q)
    (f g : Lp ℂ 2 (WeightedArea Q)) :
    inner ℂ f g = ∫ x : D, conj (Real.exp (-Q x.val) • f x.val) *
      (Real.exp (-Q x.val) • g x.val) ∂diskMeasure := by
  let F (x : ℂ) := conj (Real.exp (-Q x) • f x) * (Real.exp (-Q x) • g x)
  change inner ℂ f g = ∫ x : D, F x.val ∂(dA.comap (Subtype.val : D → ℂ))
  rw [integral_subtype_comap (show MeasurableSet D from measurableSet_ball) F,
    diskAreaRestrict, L2.inner_def]
  refine (integral_withDensity_eq_integral_toReal_smul₀ (diskWeightMeasurable hQ)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    (fun x => inner ℂ (f x) (g x))).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [F]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, RCLike.inner_apply',
    RCLike.conj_smul, show -2 * Q x = -Q x + -Q x by ring, Real.exp_add]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

variable {Q : ℂ → ℝ}

/-- PAPER: Main Axler Zheng.tex:266-275,301-314
Each column is the embedding of the operator applied to a scaled kernel. -/
theorem weightedKernelColumn (S : H Q →L[ℂ] H Q) (z w : D) :
    weightedOpKernel Q S z w =
      weightedDiskPoint Q (S (Real.exp (-Q w.val) • K Q w)) z := by
  rw [weightedDiskPoint, LinearMapClass.map_smul_of_tower,
    inner_smul_right_eq_smul (𝕜 := ℂ) (K Q z) (S (K Q w)) (Real.exp (-Q w.val)), ← mul_smul,
    weightedOpKernel]

variable [CompleteSpace (H Q)]

/-- PAPER: Main Axler Zheng.tex:266-275,301-314
Rows and columns give absolutely integrable products even with a bounded
measurable factor in the integrated variable. -/
theorem kernelPairIntegrable (hQ : W₀ Q) (hk : kernelReproducesOnDisk Q)
    (S T : H Q →L[ℂ] H Q) (z w : D) {p : D → ℂ} {c : ℝ}
    (hp : Measurable p) (hb : ∀ x, ‖p x‖ ≤ c) :
    Integrable (fun x => weightedOpKernel Q S z x * (p x * weightedOpKernel Q T x w))
      diskMeasure := by
  have hm (f : H Q) : MemLp (weightedDiskPoint Q f) 2 diskMeasure :=
    (weightedDiskNorm hQ hk f).trans_lt (Lp.memLp f.val).eLpNorm_lt_top
  let u := adjoint S (Real.exp (-Q z.val) • K Q z)
  let v := T (Real.exp (-Q w.val) • K Q w)
  have hr : MemLp (weightedOpKernel Q S z) 2 diskMeasure := by
    rw [show weightedOpKernel Q S z = _ from funext (weightedKernelRow S z)]
    exact (hm u).mono ((Complex.continuous_conj.comp (weightedDiskRep hQ hk u).1).aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp [u])
  have hc : MemLp (fun x => p x * weightedOpKernel Q T x w) 2 diskMeasure := by
    simp only [weightedKernelColumn T]
    refine (hm v).of_le_mul (c := c)
      (hp.mul (weightedDiskRep hQ hk v).1.measurable).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  exact hr.integrable_mul hc

/-- PAPER: Main Axler Zheng.tex:301-314
Composition of arbitrary bounded operators corresponds to kernel composition. -/
theorem weightedKernel_mul (hQ : W₀ Q) (hk : kernelReproducesOnDisk Q)
    (S T : H Q →L[ℂ] H Q) :
    weightedOpKernel Q (S * T) = kernelProduct (weightedOpKernel Q S) (weightedOpKernel Q T) := by
  funext z w
  let u := adjoint S (Real.exp (-Q z.val) • K Q z)
  let v := T (Real.exp (-Q w.val) • K Q w)
  have he : weightedOpKernel Q (S * T) z w = inner ℂ u.val v.val := by
    change weightedOpKernel Q (S * T) z w = inner ℂ u v
    rw [weightedKernelColumn, weightedDiskPoint, mul_apply_eq_comp]
    unfold u v
    rw [adjoint_inner_left]
    exact (inner_smul_left_eq_smul (𝕜 := ℂ) (K Q z) _ (Real.exp (-Q z.val))).symm
  rw [he, diskInnerIntegral hQ, kernelProduct]
  apply integral_congr_ae
  filter_upwards [(weightedDiskRep hQ hk u).2, (weightedDiskRep hQ hk v).2] with x hu hv
  rw [weightedKernelRow S, weightedKernelColumn T, ← hu, ← hv]

/-- PAPER: Main Axler Zheng.tex:266-275
The Toeplitz kernel has the bounded symbol between two projection kernels. -/
theorem weightedKernel_toeplitz (hQ : W₀ Q) (hk : kernelReproducesOnDisk Q)
    (φ : Lp ℂ ∞ dA) {p : ℂ → ℂ} (hp : ⇑φ =ᵐ[dA] p) :
    weightedOpKernel Q (T Q φ) = kernelProduct (weightedOpKernel Q 1)
      (fun x w => p x.val * weightedOpKernel Q 1 x w) := by
  funext z w
  let u := Real.exp (-Q z.val) • K Q z
  let v := Real.exp (-Q w.val) • K Q w
  have he : weightedOpKernel Q (T Q φ) z w = inner ℂ u.val (multiplication Q φ v.val) := by
    rw [weightedKernelColumn, weightedDiskPoint,
      ← inner_smul_left_eq_smul (𝕜 := ℂ) (K Q z) _ (Real.exp (-Q z.val))]
    unfold T Pω
    rw [dite_eq_left (inferInstance : CompleteSpace (H Q))]
    exact (H Q).inner_orthogonalProjectionOnto_eq_of_mem_left u _
  rw [he, diskInnerIntegral hQ, kernelProduct]
  have hp' : ⇑φ =ᵐ[WeightedArea Q] p := (withDensity_absolutelyContinuous _ _).ae_le hp
  apply integral_congr_ae
  filter_upwards [(weightedDiskRep hQ hk u).2, (weightedDiskRep hQ hk v).2,
    weightedAreaToDiskAE hQ (multiplicationSpec Q φ v.val), weightedAreaToDiskAE hQ hp']
    with x hu hv hm he'
  rw [weightedKernelRow (1 : H Q →L[ℂ] H Q) z x, weightedKernelColumn _ x w,
    adjoint_one, one_apply_eq_self, one_apply_eq_self, hm, he']
  change conj (Real.exp (-Q x.val) • u.val x.val) *
    (Real.exp (-Q x.val) • (p x.val * v.val x.val)) =
      conj (weightedDiskPoint Q u x) * (p x.val * weightedDiskPoint Q v x)
  rw [hu, hv]
  simp only [Complex.real_smul]
  ring


end AxlerZhengPaper.Analysis
