import AxlerZhengPaper.Model.Prelude

/-!
# Embedding the weighted Bergman space into L² of normalized area

The disk measure is the pullback of normalized area along the subtype inclusion.
For reproducing kernels, the isometric embedding uses the continuous representative
given by evaluation.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: Restricting normalized disk area to the disk has no effect.
TEXLINE: Main Axler Zheng.tex:27-31 -/
theorem diskAreaRestrict : dA.restrict D = dA := by
  rw [dA, Measure.restrict_smul, Measure.restrict_restrict_of_subset Set.Subset.rfl]

/-- INTERNAL: The density only requires measurability on the open disk.
TEXLINE: Main Axler Zheng.tex:27-31 -/
theorem diskWeightMeasurable {Q : ℂ → ℝ} (hQ : W₀ Q) :
    AEMeasurable (fun z => ENNReal.ofReal (Real.exp (-2 * Q z))) dA := by
  rw [← diskAreaRestrict]
  exact (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hQ.1.continuousOn))).aemeasurable measurableSet_ball

/-- INTERNAL: Positive density transfers almost everywhere statements to disk area.
TEXLINE: Main Axler Zheng.tex:343-352 -/
theorem weightedAreaToDiskAE {Q : ℂ → ℝ} (hQ : W₀ Q) {p : ℂ → Prop}
    (h : ∀ᵐ z ∂WeightedArea Q, p z) :
    ∀ᵐ z ∂(dA.comap (Subtype.val : D → ℂ)), p z.val := by
  rw [← ae_restrict_iff_subtype (show MeasurableSet D from measurableSet_ball), diskAreaRestrict]
  filter_upwards [(ae_withDensity_iff' (diskWeightMeasurable hQ)).mp h] with z hz
  exact hz (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

/-- PAPER: Main Axler Zheng.tex:32,343-351
Pointwise evaluation by the reproducing kernel on every holomorphic representative. -/
def kernelReproducesOnDisk (Q : ℂ → ℝ) : Prop :=
  ∀ (f : H Q) (g : ℂ → ℂ), DifferentiableOn ℂ g D → ⇑f.val =ᵐ[WeightedArea Q] g →
    ∀ z : D, inner ℂ (K Q z) f = g z.val

/-- PAPER: Main Axler Zheng.tex:343-346 -/
def weightedDiskPoint (Q : ℂ → ℝ) (f : H Q) (z : D) : ℂ :=
  Real.exp (-Q z.val) • inner ℂ (K Q z) f

/-- INTERNAL: A continuous representative of the image under the embedding.
TEXLINE: Main Axler Zheng.tex:343-346 -/
theorem weightedDiskRep {Q : ℂ → ℝ} (hQ : W₀ Q) (hk : kernelReproducesOnDisk Q)
    (f : H Q) :
    Continuous (weightedDiskPoint Q f) ∧
      weightedDiskPoint Q f =ᵐ[dA.comap (Subtype.val : D → ℂ)]
        fun z => Real.exp (-Q z.val) • f.val z.val := by
  obtain ⟨g, hg, he⟩ := f.property
  have h : weightedDiskPoint Q f = fun z : D => Real.exp (-Q z.val) • g z.val := by
    funext z
    rw [weightedDiskPoint, hk f g hg he]
  rw [h]
  constructor
  · exact (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg).smul hg.continuousOn.domRestrict
  · filter_upwards [weightedAreaToDiskAE hQ he] with z hz
    rw [hz]

/-- PAPER: Main Axler Zheng.tex:343-344
The square root of the density exactly transfers the L² seminorm. -/
theorem weightedDiskNorm {Q : ℂ → ℝ} (hQ : W₀ Q) (hk : kernelReproducesOnDisk Q)
    (f : H Q) :
    eLpNorm (weightedDiskPoint Q f) 2 (dA.comap (Subtype.val : D → ℂ)) =
      eLpNorm f.val 2 (WeightedArea Q) := by
  obtain ⟨hc, he⟩ := weightedDiskRep hQ hk f
  have hf := Lp.aestronglyMeasurable f.val
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hc.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  congr 1
  have hchange := lintegral_withDensity_eq_lintegral_mul₀' (diskWeightMeasurable hQ)
    (hf.aemeasurable.enorm.pow_const (2 : ℕ))
  refine Eq.trans ?_ hchange.symm
  let G := fun z : ℂ => ENNReal.ofReal (Real.exp (-2 * Q z)) * ‖f.val z‖ₑ ^ 2
  have hG : (∫⁻ z : D, G z.val ∂(dA.comap (Subtype.val : D → ℂ))) =
      ∫⁻ z, G z ∂dA := by
    rw [lintegral_subtype_comap (show MeasurableSet D from measurableSet_ball) G,
      diskAreaRestrict]
  refine Eq.trans ?_ hG
  apply lintegral_congr_ae
  filter_upwards [he] with z hz
  dsimp only [G]
  rw [hz, enorm_smul, mul_pow, ← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, sq (Real.exp _), ← Real.exp_add,
    show -Q z.val + -Q z.val = -2 * Q z.val by ring]

/-- PAPER: Main Axler Zheng.tex:343-346
The weighted inclusion is an isometry with the specified representative. -/
theorem weightedDiskIsometry {Q : ℂ → ℝ} (hQ : W₀ Q) (hk : kernelReproducesOnDisk Q) :
    ∃ U : H Q →ₗᵢ[ℂ] Lp ℂ 2 (dA.comap (Subtype.val : D → ℂ)),
      ∀ f, ⇑(U f) =ᵐ[dA.comap (Subtype.val : D → ℂ)] weightedDiskPoint Q f := by
  have hl (f : H Q) : MemLp (weightedDiskPoint Q f) 2 (dA.comap (Subtype.val : D → ℂ)) :=
    (weightedDiskNorm hQ hk f).trans_lt (Lp.memLp f.val).eLpNorm_lt_top
  let U : H Q →ₗᵢ[ℂ] Lp ℂ 2 (dA.comap (Subtype.val : D → ℂ)) :=
    { toFun := fun f => (hl f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hl (f + g)).coeFn_toLp, Lp.coeFn_add ((hl f).toLp _) ((hl g).toLp _),
          (hl f).coeFn_toLp, (hl g).coeFn_toLp] with z hx hy hz hw
        rw [hx, hy, Pi.add_apply, hz, hw]
        simp only [weightedDiskPoint, inner_add_right, smul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(hl (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hl f).toLp _),
          (hl f).coeFn_toLp] with z hx hy hz
        rw [hx, RingHom.id_apply, hy, Pi.smul_apply, hz]
        unfold weightedDiskPoint
        rw [inner_smul_right (K Q z) f c, Complex.real_smul, Complex.real_smul, smul_eq_mul]
        ring
      norm_map' := by
        intro f
        change ‖(hl f).toLp _‖ = ‖f.val‖
        rw [Lp.norm_toLp, weightedDiskNorm hQ hk, Lp.norm_def] }
  exact ⟨U, fun f => (hl f).coeFn_toLp⟩

end AxlerZhengPaper.Analysis
