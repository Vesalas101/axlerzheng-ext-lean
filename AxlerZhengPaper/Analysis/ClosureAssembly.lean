import AxlerZhengPaper.Analysis.ClosureLocalized

/-! # Passage to the norm closure
Choose a single norm approximant T, its tail radius d, and then the larger
cutoff radius R. Only after these choices do we shrink the annulus.
-/

noncomputable section
open MeasureTheory Filter Function
open scoped ENNReal Classical

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ} {ρ : D → ℝ} {R d r a b c : ℝ} {F : D → D → ℂ}

/-- PAPER: Main Axler Zheng.tex:551-562. The Schur cost of removing the cutoff
is at most b times the original bound plus the tail at d. -/
theorem cutoffErrorSchur (hp : ∀ z, 0 < ρ z) (hR : 0 < R)
    (hm : Measurable (uncurry F)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hF : SchurBound F a) (ht : SchurBound (kernelTail ρ d F) c)
    (ho : ∀ z w : D, r < ‖z.val‖ → r < ‖w.val‖ → nearScale ρ d z w →
      1 - overlap ρ R z w ≤ b) :
    SchurBound (fun z w => annulusKernel r F z w -
      windowKernel ρ R (annulusKernel r F) z w) (b * a + c) := by
  have hmul := hF.left_mul (p := fun _ => (b : ℂ)) hb
    (fun _ => by rw [Complex.norm_real, Real.norm_of_nonneg hb])
  have hm' : Measurable (uncurry (fun z w => (b : ℂ) * F z w)) := measurable_const.mul hm
  have hsum := SchurBound.plus hm' (mul_nonneg hb ha) hc hmul ht
  apply hsum.mono_norm
  intro z w
  by_cases h : r < ‖z.val‖ ∧ r < ‖w.val‖
  · have hnorm (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
        ‖(u : ℂ) * F z w‖ₑ ≤ ‖(v : ℂ) * F z w‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm ((v : ℂ) * F z w), norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu,
        Real.norm_of_nonneg (hu.trans huv)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right huv (norm_nonneg _))
    have he : F z w - (overlap ρ R z w : ℂ) * F z w =
        ((1 - overlap ρ R z w : ℝ) : ℂ) * F z w := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    obtain ⟨hm0, hm1⟩ := overlap_bounds hp hR z w
    rw [windowKernel, annulusKernel, ite_eq_left h, he, kernelTail]
    split
    · rename_i hn
      rw [add_zero]
      exact hnorm _ _ (sub_nonneg.mpr hm1) (ho z w h.1 h.2 hn)
    · have hadd : (b : ℂ) * F z w + F z w = ((b + 1 : ℝ) : ℂ) * F z w := by
        rw [Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]
      rw [hadd]
      exact hnorm _ _ (sub_nonneg.mpr hm1) (by linarith)
  · simp [windowKernel, annulusKernel, h]

/-- PAPER: Main Axler Zheng.tex:551-562. The operator estimate for one approximant. -/
theorem cutoffErrorNorm (hρ : ScaleFor Q ρ) (hR : 0 < R)
    {J : DiskL2 →ₗᵢ[ℂ] WindowL2} (hJ : ∀ f, ∀ᵐ x ∂planeArea, ∀ᵐ z ∂diskMeasure,
      J f x z = (diskWindow ρ R z x : ℂ) * f z)
    (hm : Measurable (uncurry F)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hF : SchurBound F a) (ht : SchurBound (kernelTail ρ d F) c)
    (ho : ∀ z w : D, r < ‖z.val‖ → r < ‖w.val‖ → nearScale ρ d z w →
      1 - overlap ρ R z w ≤ b)
    {X : DiskL2 →L[ℂ] DiskL2} (hx : representsKernel X (annulusKernel r F)) :
    ‖X - windowCutoff J X‖ ≤ b * a + c := by
  have han : SchurBound (annulusKernel r F) a := by
    apply hF.mono_norm
    intro z w
    unfold annulusKernel
    split <;> simp
  have hw := han.mono_norm (windowKernel_le hρ.1 hR _)
  have hcut := windowCutoff_kernel hρ.2.1 hρ.1 hR hJ hx hw
  exact ((kernelForm_of_represents hx han).sub hcut).norm_le (by positivity)
    (cutoffErrorSchur hρ.1 hR hm ha hb hc hF ht ho)

/-- PAPER: Main Axler Zheng.tex:550-556. Contractivity gives the uniform factor two. -/
theorem compareCutoff [CompleteSpace (H Q)] (J : DiskL2 →ₗᵢ[ℂ] WindowL2)
    {V : H Q →L[ℂ] DiskL2} (hv : ‖V‖ ≤ 1) (S T : H Q →L[ℂ] H Q) :
    ‖diskLift V S‖ ≤ ‖windowCutoff J (diskLift V S)‖ + 2 * ‖S - T‖ +
      ‖diskLift V T - windowCutoff J (diskLift V T)‖ := by
  let A := diskLift V S
  let B := diskLift V T
  let P := windowCutoff J
  have he : A - B = diskLift V (S - T) := by
    ext1 f
    simp [A, B, diskLift]
  have h : ‖A - B‖ ≤ ‖S - T‖ := he ▸ diskLift_bound hv (S - T)
  have h' : ‖P B - P A‖ ≤ ‖S - T‖ := by
    rw [norm_sub_rev, ← map_sub]
    exact (windowCutoff_bound J _).trans h
  change ‖A‖ ≤ ‖P A‖ + 2 * ‖S - T‖ + ‖B - P B‖
  linarith only [h, h', norm_sub_norm_le A B, norm_sub_norm_le B (P B),
    norm_sub_norm_le (P B) (P A)]

/-- PAPER: Main Axler Zheng.tex:550-568. The epsilon form of (annulus) on a
whole terminal interval of radii. No estimate for the Schur norm of S is used. -/
theorem smallAnnulusOfClosure [CompleteSpace (H Q)] (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    {S : H Q →L[ℂ] H Q} (hS : S ∈ closure (A_rho Q ρ)) (hz : BoundaryZero (Berezin Q S))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ r ≥ t, ∀ V : H Q →L[ℂ] DiskL2, ‖V‖ ≤ 1 →
      (∀ f, ⇑(V f) =ᵐ[diskMeasure] fun z =>
        if r < ‖z.val‖ then weightedDiskPoint Q f z else 0) → ‖diskLift V S‖ < ε := by
  let δ := ε / 6
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨T, hT, hst⟩ := (Metric.mem_closure_iff (a := S) (s := A_rho Q ρ)).mp hS δ hδ
  rw [A_rho_eq_schurAlgebra hQ hρ] at hT
  have hstNorm : ‖S - T‖ < δ := (dist_eq_norm S T).symm.trans_lt hst
  have hloc : schurLocalized ρ (weightedOpKernel Q T) := hT
  obtain ⟨a, ha, hF⟩ := hloc.2.1
  obtain ⟨d, hd, ht⟩ := hloc.2.2 δ hδ
  let b := δ / a
  have hb : 0 < b := div_pos hδ ha
  obtain ⟨R, hmax⟩ := exists_gt (max d (2 * d / (b / 2)))
  obtain ⟨hdR, hlarge⟩ := max_lt_iff.mp hmax
  have hR := hd.trans hdR
  have hc : 2 * d / R ≤ b / 2 := by
    rw [div_le_iff₀ hR, mul_comm (b / 2)]
    exact ((div_lt_iff₀ (by positivity : 0 < b / 2)).mp hlarge).le
  obtain ⟨J, hJ⟩ := exists_window_isometry hρ.2.1 hρ.1 hR
  obtain ⟨u, hu, ho⟩ := cutoffOverlap hρ.2.1 hρ.1 hd hdR (half_pos hb)
  obtain ⟨v, hv, hs⟩ := localizedCutoff hQ hρ hz hR hJ hδ
  refine ⟨max (1/2) (max u v), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (max_lt hu hv), fun r hr V hV he => ?_⟩
  obtain ⟨hur, hvr⟩ := max_le_iff.mp ((le_max_right _ _).trans hr)
  have hov (z w : D) (hz' : r < ‖z.val‖) (hw : r < ‖w.val‖) (hn : nearScale ρ d z w) :
      1 - overlap ρ R z w ≤ b :=
    (ho z w (hur.trans_lt hz') (hur.trans_lt hw) hn).trans (by linarith)
  have herr := cutoffErrorNorm hρ hR hJ hloc.1 ha.le hb.le hδ.le hF ht hov
    (annulusKernel_rep hQ he T)
  have hba : b * a = δ := div_mul_cancel₀ _ ha.ne'
  rw [hba] at herr
  refine (compareCutoff J hV S T).trans_lt ?_
  linarith only [hs r hvr V he, hstNorm, herr, show 6 * δ = ε by unfold δ; ring, hδ]

/-- PAPER: Main Axler Zheng.tex:473-568. Sufficiency in Theorem 2. -/
theorem compactOfClosure (hQ : W₀ Q) (hρ : AdmissibleScale Q ρ)
    {S : H Q →L[ℂ] H Q} (hS : S ∈ closure (A_rho Q ρ)) (hz : BoundaryZero (Berezin Q S)) :
    IsCompactOperator S := by
  let _ := (bergmanComplete hQ).1
  apply compactOfAnnulus hQ hρ S
  intro ε hε
  obtain ⟨t, ht, ht1, hs⟩ := smallAnnulusOfClosure hQ hρ hS hz hε
  exact ⟨t, ht, ht1, hs t le_rfl⟩

#print axioms cutoffErrorSchur
#print axioms cutoffErrorNorm
#print axioms compareCutoff
#print axioms smallAnnulusOfClosure
#print axioms compactOfClosure

end AxlerZhengPaper.Analysis
