import AxlerZhengPaper.Analysis.DecayFar

/-!
# The decay estimate (7)

`decayEstimateProof : W₀ Q → ScaleFor Q ρ → DecayEstimate Q ρ` discharges the hypothesis (7)
(manuscript lines 87–96) in two cases:

* for nearby points (`|a − b| < δ(ρ(a) + ρ(b))`) the scales are comparable, so Cauchy–Schwarz and
  the upper half of (6) give `|B(a, b)| ≲ 1/(ρ(a)ρ(b))` and the power factor is bounded below;
* for separated points `farDecay` gives `|B(a, b)| ≲ e^{−ε d_ρ(b,a)}/(ρ(a)ρ(b))`, and the growth
  bound (G) (`exp_neg_chainDist_le`) converts the exponential into `(ρ(a)/|a − b|)^M`. Exchanging
  `a` and `b` (the kernel is Hermitian) gives `ρ(b)` in place of `ρ(a)`, hence the minimum of the
  scales.
-/

noncomputable section
open MeasureTheory Metric Complex Set ChainDist ComplexConjugate
open scoped InnerProductSpace

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ} {ρ : D → ℝ}

/-- The kernel of the identity is Hermitian, so its modulus is symmetric. -/
theorem norm_weightedOpKernel_one_symm (z w : D) :
    ‖weightedOpKernel Q 1 z w‖ = ‖weightedOpKernel Q 1 w z‖ := by
  simp only [weightedOpKernel, ContinuousLinearMap.one_apply, norm_smul]
  rw [← inner_conj_symm (K Q w) (K Q z), RCLike.norm_conj, mul_comm (Real.exp (-Q z.val))]

/-- Cauchy–Schwarz and the upper half of (6). -/
theorem norm_weightedOpKernel_one_le {Cu : ℝ}
    (hup : ∀ z : D, Real.exp (-Q z.val) * ‖K Q z‖ ≤ Cu / ρ z) (z w : D) :
    ‖weightedOpKernel Q 1 z w‖ ≤ Cu / ρ z * (Cu / ρ w) := by
  simp only [weightedOpKernel, ContinuousLinearMap.one_apply, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  calc Real.exp (-Q z.val) * Real.exp (-Q w.val) * ‖⟪K Q z, K Q w⟫_ℂ‖
      ≤ Real.exp (-Q z.val) * Real.exp (-Q w.val) * (‖K Q z‖ * ‖K Q w‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
    _ = (Real.exp (-Q z.val) * ‖K Q z‖) * (Real.exp (-Q w.val) * ‖K Q w‖) := by ring
    _ ≤ Cu / ρ z * (Cu / ρ w) :=
        mul_le_mul (hup z) (hup w) (by positivity) ((by positivity : (0:ℝ) ≤ _).trans (hup z))

/-- PAPER: Main Axler Zheng.tex:87-96 (estimate (7))
**The decay estimate (7).** For `Q ∈ W₀` with admissible scale `ρ`, for every real `M > 0`,
`|B(z, w)| ≤ C (ρ(z)ρ(w))⁻¹ (min(ρ(z), ρ(w))/|z − w|)^M` for distinct `z, w`. -/
theorem decayEstimateProof (hQ : W₀ Q) (hρ : ScaleFor Q ρ) : DecayEstimate Q ρ := by
  intro M hM
  obtain ⟨hpos, ⟨⟨L, hL, hlip⟩, -, -⟩, -⟩ := id hρ
  set δ := 1 / (2 * (L + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδL : δ * L ≤ 1 / 2 := by
    rw [hδdef, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨ε, C₁, hε, hC₁, hfar⟩ := farDecay hQ hρ hlip hL hδ hδL
  obtain ⟨CG, hCG, hG⟩ := exp_neg_chainDist_le hpos hρ.2.1 hε hM
  obtain ⟨Cu, hCu, hup⟩ := diagonalUpperEstimate hQ hρ
  refine ⟨max (C₁ * CG) (Cu ^ 2 * (4 * δ) ^ M), by positivity, fun z w hzw => ?_⟩
  have hρz := hpos z
  have hρw := hpos w
  set t := ‖z.val - w.val‖ with ht
  have ht0 : 0 < t := by
    rw [ht, norm_pos_iff, sub_ne_zero]; exact fun h => hzw (Subtype.ext h)
  have hm0 : 0 < min (ρ z) (ρ w) := lt_min hρz hρw
  have hpow0 : 0 ≤ (min (ρ z) (ρ w) / t) ^ M := by positivity
  rcases le_or_gt (δ * (ρ z + ρ w)) t with hft | hnt
  · -- separated points: `farDecay`, (G), and symmetry
    have hfar' : δ * (ρ w + ρ z) ≤ ‖w.val - z.val‖ := by
      rw [norm_sub_rev, add_comm]; exact hft
    have h1 : ‖weightedOpKernel Q 1 z w‖ ≤ C₁ * CG / (ρ z * ρ w) * (ρ z / t) ^ M := by
      refine (hfar z w hft).trans ?_
      have := hG w z (Ne.symm hzw)
      rw [norm_sub_rev] at this
      calc C₁ / (ρ z * ρ w) * Real.exp (-(ε * chainDist ρ w z))
          ≤ C₁ / (ρ z * ρ w) * (CG * (ρ z / t) ^ M) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h2 : ‖weightedOpKernel Q 1 z w‖ ≤ C₁ * CG / (ρ z * ρ w) * (ρ w / t) ^ M := by
      rw [norm_weightedOpKernel_one_symm]
      refine (hfar w z hfar').trans ?_
      have := hG z w hzw
      calc C₁ / (ρ w * ρ z) * Real.exp (-(ε * chainDist ρ z w))
          ≤ C₁ / (ρ w * ρ z) * (CG * (ρ w / t) ^ M) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h3 : ‖weightedOpKernel Q 1 z w‖ ≤ C₁ * CG / (ρ z * ρ w) *
        (min (ρ z) (ρ w) / t) ^ M := by
      rcases min_choice (ρ z) (ρ w) with h | h <;> rw [h] <;> assumption
    refine h3.trans ?_
    gcongr
    exact le_max_left _ _
  · -- nearby points: comparable scales and the upper half of (6)
    have hdiff := hlip z w
    rw [abs_le] at hdiff
    have hLt : L * t ≤ (ρ z + ρ w) / 2 := by
      have := mul_le_mul_of_nonneg_left hnt.le hL.le
      have e : L * (δ * (ρ z + ρ w)) = δ * L * (ρ z + ρ w) := by ring
      nlinarith
    have hsum : ρ z + ρ w ≤ 4 * min (ρ z) (ρ w) := by
      rcases min_choice (ρ z) (ρ w) with h | h <;> rw [h] <;> linarith
    have hratio : 1 ≤ 4 * δ * (min (ρ z) (ρ w) / t) := by
      rw [mul_div_assoc', le_div_iff₀ ht0]
      have := mul_le_mul_of_nonneg_left hsum hδ.le
      nlinarith
    have hone : 1 ≤ (4 * δ) ^ M * (min (ρ z) (ρ w) / t) ^ M := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.one_le_rpow hratio hM.le
    have hcs := norm_weightedOpKernel_one_le hup z w
    calc ‖weightedOpKernel Q 1 z w‖ ≤ Cu / ρ z * (Cu / ρ w) := hcs
      _ = Cu ^ 2 / (ρ z * ρ w) * 1 := by ring
      _ ≤ Cu ^ 2 / (ρ z * ρ w) * ((4 * δ) ^ M * (min (ρ z) (ρ w) / t) ^ M) :=
          mul_le_mul_of_nonneg_left hone (by positivity)
      _ = Cu ^ 2 * (4 * δ) ^ M / (ρ z * ρ w) * (min (ρ z) (ρ w) / t) ^ M := by ring
      _ ≤ max (C₁ * CG) (Cu ^ 2 * (4 * δ) ^ M) / (ρ z * ρ w) * (min (ρ z) (ρ w) / t) ^ M := by
          gcongr; exact le_max_right _ _

/-- PAPER: Main Axler Zheng.tex:97-100 (estimate (8))
**The integral estimate (8)**, now unconditional: `integralEstimateOfDecay` with (7). -/
theorem integralEstimateProof (hQ : W₀ Q) (hρ : ScaleFor Q ρ) : IntegralEstimate Q :=
  integralEstimateOfDecay hQ hρ (decayEstimateProof hQ hρ)

end AxlerZhengPaper.Analysis
