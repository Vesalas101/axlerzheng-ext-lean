import AxlerZhengPaper.Analysis.BergmanPointwiseBound

/-! # Lemma C at a fixed admissible scale

The compactness argument uses only the upper diagonal estimate. Lemma A
enters when passing from vanishing of the Berezin transform to local decay.
-/

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:333-421
The core of Lemma C for any bounded operator. The same scale controls
the near-diagonal matrix coefficients and the Schur tails. -/
theorem compactOfLocalPairDecay {Q : ℂ → ℝ} (hQ : W₀ Q)
    {ρ : D → ℝ} (hρ : ScaleFor Q ρ) {S : H Q →L[ℂ] H Q}
    (hlocal : localPairDecay Q ρ S)
    (htail : schurTailSmall ρ (weightedOpKernel Q S)) :
    IsCompactOperator S := by
  obtain ⟨C, hC, hb⟩ := bergmanPointwiseBound hQ ρ hρ
  have hc : Continuous (fun z : D => C / ρ z / Real.exp (-Q z.val)) :=
    (continuous_const.div (scaleContinuous hρ.2.1) (fun z => (hρ.1 z).ne')).div
      (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg)
      (fun z => (Real.exp_pos _).ne')
  let _ : CompleteSpace (H Q) := bergmanCompleteOfLocalBound hb hc
  refine compactOfRepresentedKernel hρ hlocal htail hC ?_
    (weightedKernelFactorization hQ (bergmanKernelSpec hb hc) S) boundedKernelDiskCompact
  intro z
  rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _)]
  have := hρ.1 z
  exact bergmanKernelNormBound hb hc z (by positivity)

/-- PAPER: Main Axler Zheng.tex:333-341,352-362
Lemma C with the implication from Lemma A explicit. Localization is
assumed directly for S, with no restriction to the Toeplitz algebra. -/
theorem boundaryZeroCompactOfLocalization {Q : ℂ → ℝ} (hQ : W₀ Q)
    {ρ : D → ℝ} (hρ : ScaleFor Q ρ) {S : H Q →L[ℂ] H Q}
    (lemmaA : BoundaryZero (Berezin Q S) → localPairDecay Q ρ S)
    (htail : schurTailSmall ρ (weightedOpKernel Q S))
    (hz : BoundaryZero (Berezin Q S)) : IsCompactOperator S :=
  compactOfLocalPairDecay hQ hρ (lemmaA hz) htail

end AxlerZhengPaper.Analysis
