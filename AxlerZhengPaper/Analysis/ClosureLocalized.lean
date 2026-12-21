import AxlerZhengPaper.Analysis.ClosureGeometry
import AxlerZhengPaper.Analysis.ClosureCutoffKernel
import AxlerZhengPaper.Analysis.LemmaALocalVanishing

/-! # Smallness of the localized annular operator -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace AxlerZhengPaper.Analysis

variable {ρ : D → ℝ} {R : ℝ} {Q : ℂ → ℝ}

/-- PAPER: Main Axler Zheng.tex:538-548. Multiplication by m decreases each entry. -/
theorem windowKernel_le (hp : ∀ z, 0 < ρ z) (hR : 0 < R) (F : D → D → ℂ) (z w : D) :
    ‖windowKernel ρ R F z w‖ₑ ≤ ‖F z w‖ₑ := by
  obtain ⟨h, h'⟩ := overlap_bounds hp hR z w
  rw [← ofReal_norm, ← ofReal_norm (F z w), windowKernel, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg h]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) h')

/-- PAPER: Main Axler Zheng.tex:538-548. For fixed R the localized Schur norm
tends to zero. The near-boundary estimate of Lemma C uses Lemma A at 3R. -/
theorem localizedSchur (hQ : W₀ Q) (hρ : ScaleFor Q ρ) {S : H Q →L[ℂ] H Q}
    (hS : BoundaryZero (Berezin Q S)) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, t < 1 ∧ ∀ r ≥ t,
      SchurBound (windowKernel ρ R (annulusKernel r (weightedOpKernel Q S))) ε := by
  obtain ⟨C, hC, hdiag⟩ := diagonalUpperEstimate hQ hρ
  obtain ⟨u, _, hu, hnear⟩ := nearBoundaryEstimate hρ (localPairDecayOfBerezin hQ ρ hρ S hS)
    hC hdiag (show 0 < 3 * R by positivity) hε
  obtain ⟨v, hv, hsup⟩ := cutoffSupport hρ.2.1 hR
  refine ⟨max u v, max_lt hu hv, fun r hr => hnear.mono_norm ?_⟩
  intro z w
  by_cases ha : r < ‖z.val‖ ∧ r < ‖w.val‖
  · by_cases hm : 0 < overlap ρ R z w
    · have hvr := (le_max_right _ _).trans hr
      have hs := hsup z w (hvr.trans_lt ha.1) (hvr.trans_lt ha.2) hm
      have hz := ((le_max_left _ _).trans hr).trans_lt ha.1
      refine (windowKernel_le hρ.1 hR _ z w).trans ?_
      rw [annulusKernel, ite_eq_left ha, boundarySlice, ite_eq_left ⟨hs, Or.inl hz⟩]
    · have hz := le_antisymm (le_of_not_gt hm) (overlap_bounds hρ.1 hR z w).1
      simp [windowKernel, hz]
  · simp [windowKernel, annulusKernel, ha]

/-- PAPER: Main Axler Zheng.tex:538-548. Equation (localized), uniformly
for the restricted embeddings on all sufficiently thin annuli. -/
theorem localizedCutoff [CompleteSpace (H Q)] (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    {S : H Q →L[ℂ] H Q} (hS : BoundaryZero (Berezin Q S)) (hR : 0 < R)
    {J : DiskL2 →ₗᵢ[ℂ] WindowL2} (hJ : ∀ f, ∀ᵐ x ∂planeArea, ∀ᵐ z ∂diskMeasure,
      J f x z = (diskWindow ρ R z x : ℂ) * f z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, t < 1 ∧ ∀ r ≥ t, ∀ V : H Q →L[ℂ] DiskL2,
      (∀ f, ⇑(V f) =ᵐ[diskMeasure] fun z =>
        if r < ‖z.val‖ then weightedDiskPoint Q f z else 0) →
      ‖windowCutoff J (diskLift V S)‖ ≤ ε := by
  obtain ⟨t, ht, hb⟩ := localizedSchur hQ hρ hS hR hε
  refine ⟨t, ht, fun r hr V hv => ?_⟩
  exact (windowCutoff_kernel hρ.2.1 hρ.1 hR hJ (annulusKernel_rep hQ hv S) (hb r hr)).norm_le
    hε.le (hb r hr)

#print axioms windowKernel_le
#print axioms localizedSchur
#print axioms localizedCutoff

end AxlerZhengPaper.Analysis
