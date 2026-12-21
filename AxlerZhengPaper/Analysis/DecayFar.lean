import AxlerZhengPaper.Analysis.KernelEstimateTools

/-!
# Exponential decay of the Bergman kernel for separated points

For `a, b ∈ 𝔻` whose disks `D(a, δρ(a))` and `D(b, δρ(b))` are far apart
(`δ(ρ(a) + ρ(b)) ≤ |a − b|`), a weighted ∂̄ argument gives
`|B(a, b)| ≤ C₁ e^{−ε d_ρ(b, a)} / (ρ(a)ρ(b))` (`farDecay`):

* `F = χ K_b` with `χ` a cutoff at `a` (one on the half disk); `u = (I − P)F = F − h` with `h`
  the holomorphic representative of `Pω F`, and `h(b) = ⟨F, K_b⟩ = π⁻¹ ∫ χ |K_b|² e^{−2Q}`;
* (B) with `ψ = ε₀ min(d_ρ(·, a), d_ρ(b, a))`: on `D(b, δρ(b)/2)` one has `F = 0` and
  `ψ ≥ ε₀(d_ρ(b, a) − 2δ)`, and on the support of `∂̄χ` one has `ψ ≤ 2ε₀δ` and
  `|∂̄χ|²/λ ≲ 1`; so (C) at `b` bounds `|h(b)|` by `e^{−ε₀ d_ρ(b,a)} ‖K_b‖`;
* (C) at `a` on the half disk bounds `|K_b(a)|²e^{−2Q(a)}` by the cutoff mass `π |h(b)|`, *by
  inequality*; taking square roots halves the rate.
-/

noncomputable section
open MeasureTheory Metric Complex Set Laplacian ChainDist ComplexConjugate
open scoped ContDiff InnerProductSpace

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ} {ρ : D → ℝ} {L : ℝ}

/-- PAPER: Main Axler Zheng.tex:87-96 (the factor ρ retained against the cutoff
derivative) The pointwise bound for the weighted datum `|G|²/λ e^{2ψ − 2Q}` of (B). -/
theorem datum_bound (hQ : W₀ Q) (hpos : ∀ z, 0 < ρ z)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 ≤ L) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hscU : ∀ z : D, 1 / Real.sqrt (Δ Q z.val) ≤ C₀ * ρ z) {δ : ℝ} (hδ : 0 < δ)
    (hδL : δ * L ≤ 1 / 2) (a : D) {ε₀ N : ℝ} (hε₀ : 0 ≤ ε₀) {Kc : ℝ} (hKc : 0 ≤ Kc)
    {χ : ℂ → ℝ} (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ Kc / (δ * ρ a)) {k G : ℂ → ℂ}
    (hG : ∀ z ∈ D, ‖G z‖ ≤ ‖fderiv ℝ χ z‖ * ‖k z‖)
    (hG0 : ∀ z, z ∉ closedBall a.val (δ * ρ a) → G z = 0) (z : ℂ) (hz : z ∈ D) :
    ‖G z‖ ^ 2 / (Δ (fun w => 2 * Q w) z / 4) *
        Real.exp (2 * distWeight ρ a ε₀ N z - 2 * Q z) ≤
      8 * Kc ^ 2 * C₀ ^ 2 * Real.exp (4 * ε₀ * δ) / δ ^ 2 *
        (Real.exp (-(2 * Q z)) * ‖k z‖ ^ 2) := by
  have hΔ := hQ.2.1 z hz
  have hlam : Δ (fun w => 2 * Q w) z / 4 = Δ Q z / 2 := by
    rw [laplacian_two_mul hQ.1 hz]; ring
  rw [hlam]
  by_cases hzB : z ∈ closedBall a.val (δ * ρ a)
  · set z' : D := ⟨z, hz⟩
    have hz' : ‖z'.val - a.val‖ ≤ δ * ρ a := by rw [mem_closedBall, dist_eq_norm] at hzB; exact hzB
    have hρa := hpos a
    obtain ⟨-, hρz⟩ := scale_comparable hpos hlip hL hδ.le hδL hz'
    have hρz0 := hpos z'
    -- `1 ≤ 4 C₀² ρ(a)² ΔQ(z)`
    have hs := Real.sqrt_pos.2 hΔ
    have h1 : 1 ≤ C₀ * ρ z' * Real.sqrt (Δ Q z) := by
      have := hscU z'; rwa [div_le_iff₀ hs] at this
    have h2 : 1 ≤ (C₀ * ρ z') ^ 2 * Δ Q z := by
      have := pow_le_pow_left₀ zero_le_one h1 2
      rwa [one_pow, mul_pow, Real.sq_sqrt hΔ.le] at this
    have h3 : 1 ≤ 4 * C₀ ^ 2 * ρ a ^ 2 * Δ Q z := by
      have : (C₀ * ρ z') ^ 2 ≤ 4 * C₀ ^ 2 * ρ a ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hρz hC₀.le) 2
        nlinarith
      nlinarith
    -- the weight is at most `2ε₀δ` there
    have hψ : distWeight ρ a ε₀ N z ≤ 2 * ε₀ * δ := by
      rw [show z = z'.val from rfl, distWeight_of_mem]
      have := (chainDist_le_of_near hpos hlip hL hδ.le hδL hz').1
      calc ε₀ * min (chainDist ρ z' a) N ≤ ε₀ * chainDist ρ z' a :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hε₀
        _ ≤ ε₀ * (2 * δ) := mul_le_mul_of_nonneg_left this hε₀
        _ = 2 * ε₀ * δ := by ring
    have hexp : Real.exp (2 * distWeight ρ a ε₀ N z - 2 * Q z) ≤
        Real.exp (4 * ε₀ * δ) * Real.exp (-(2 * Q z)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hGz : ‖G z‖ ^ 2 ≤ (Kc / (δ * ρ a)) ^ 2 * ‖k z‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hG z hz).trans
        (mul_le_mul_of_nonneg_right (hχd z) (norm_nonneg _))) 2
    have hdiv : ‖G z‖ ^ 2 / (Δ Q z / 2) ≤ ‖G z‖ ^ 2 * (8 * C₀ ^ 2 * ρ a ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have := sq_nonneg ‖G z‖
      nlinarith
    calc ‖G z‖ ^ 2 / (Δ Q z / 2) * Real.exp (2 * distWeight ρ a ε₀ N z - 2 * Q z)
        ≤ ‖G z‖ ^ 2 * (8 * C₀ ^ 2 * ρ a ^ 2) *
            (Real.exp (4 * ε₀ * δ) * Real.exp (-(2 * Q z))) :=
          mul_le_mul hdiv hexp (Real.exp_pos _).le (by positivity)
      _ ≤ (Kc / (δ * ρ a)) ^ 2 * ‖k z‖ ^ 2 * (8 * C₀ ^ 2 * ρ a ^ 2) *
            (Real.exp (4 * ε₀ * δ) * Real.exp (-(2 * Q z))) := by gcongr
      _ = _ := by field_simp
  · rw [hG0 z hzB]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, zero_mul]
    positivity

/-- The kernel of the identity at `(a, b)` is `e^{−Q(a)−Q(b)} K_b(a)`. -/
theorem weightedOpKernel_one_eq {B : D → ℝ} {b : D} (hbE : bergmanEvalControl Q B) (hBc : Continuous B)
    {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k D)
    (hke : (((K Q b : H Q) : Lp ℂ 2 (WeightedArea Q)) : ℂ → ℂ) =ᵐ[WeightedArea Q] k) (a : D) :
    ‖weightedOpKernel Q 1 a b‖ = Real.exp (-Q a.val) * Real.exp (-Q b.val) * ‖k a.val‖ := by
  rw [weightedOpKernel, ContinuousLinearMap.one_apply, bergmanKernelSpec hbE hBc _ k hk hke a,
    norm_smul, Real.norm_of_nonneg (by positivity)]

/-- PAPER: Main Axler Zheng.tex:87-96 (decay for disjoint disks)
**Exponential decay for separated points.** -/
theorem farDecay (hQ : W₀ Q) (hρ : ScaleFor Q ρ)
    (hlip : ∀ z w : D, |ρ z - ρ w| ≤ L * ‖z.val - w.val‖) (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ)
    (hδL : δ * L ≤ 1 / 2) :
    ∃ ε C₁ : ℝ, 0 < ε ∧ 0 < C₁ ∧ ∀ a b : D, δ * (ρ a + ρ b) ≤ ‖a.val - b.val‖ →
      ‖weightedOpKernel Q 1 a b‖ ≤ C₁ / (ρ a * ρ b) * Real.exp (-(ε * chainDist ρ b a)) := by
  obtain ⟨hpos, ⟨-, hb, -⟩, c₀, C₀, hc₀, hC₀, hsc⟩ := id hρ
  have hQc : ContinuousOn Q D := hQ.1.continuousOn
  obtain ⟨ε₀, hε₀, hB⟩ := integral_distWeight_le hQ hρ
  obtain ⟨Kc, hKc, hcut⟩ := exists_cutoff_fderiv_le (E := ℂ)
  obtain ⟨Cu, hCu, hup⟩ := diagonalUpperEstimate hQ hρ
  obtain ⟨Cb, hCb, hbE⟩ := bergmanPointwiseBound hQ ρ hρ
  have hBc : Continuous (fun z : D => Cb / ρ z / Real.exp (-Q z.val)) :=
    (continuous_const.div (scaleContinuous hρ.2.1) (fun z => (hpos z).ne')).div
      (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg)
      (fun z => (Real.exp_pos _).ne')
  set α := 4 * Real.exp (δ ^ 2 / (2 * c₀ ^ 2)) / (Real.pi * δ ^ 2) with hα
  set κ := 8 * Kc ^ 2 * C₀ ^ 2 * Real.exp (4 * ε₀ * δ) / δ ^ 2 with hκ
  set c₁ := α * Real.pi
  set c₂ := α * (4 * κ) * Real.exp (4 * ε₀ * δ)
  set c₃ := Real.pi * Cu ^ 2
  refine ⟨ε₀ / 2, Real.sqrt (c₁ * Real.sqrt (c₂ * c₃)), by positivity,
    Real.sqrt_pos.2 (by positivity), fun a b hab => ?_⟩
  have hρa := hpos a
  have hρb := hpos b
  have hac := absolutelyContinuous_weightedMeasure measurableSet_D (aemeasurable_exp_two_mul hQc)
    (fun z _ => Real.exp_pos _)
  -- the cutoff at `a` and `F = χ K_b`
  obtain ⟨χ, hχ, hχ01, hχ1, hχT, hχd⟩ := hcut a.val (δ * ρ a) (by positivity)
  have hTsub : closedBall a.val (3 / 4 * (δ * ρ a)) ⊆ closedBall a.val (δ * ρ a) :=
    closedBall_subset_closedBall (by nlinarith [mul_pos hδ hρa])
  have hbig := closedBall_scale_subset hpos hlip hb hδ.le hδL a
  obtain ⟨kb, hkb, hkbe, hkbL, hkbI, hKb⟩ := kernelRep hQc b
  obtain ⟨hFC, hFw, hFd, hFd0, hF0, -⟩ := cutoffMul_props isOpen_D subset_rfl hkb hχ
    (isCompact_closedBall _ _) (hTsub.trans hbig) hχT
  set F := cutoffMul χ kb with hFdef
  have hFL : MemLp F 2 (weightedMeasure volume D fun z => Real.exp (-(2 * Q z))) := by
    refine hkbL.of_le ((hFC.continuousOn.aestronglyMeasurable measurableSet_D).mono_ac
      weightedMeasure_absolutelyContinuous) (Filter.Eventually.of_forall fun x => ?_)
    simp only [hFdef, cutoffMul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2
  set N := chainDist ρ b a with hNdef
  have hN : 0 ≤ N := chainDist_nonneg hpos b a
  set ψ := distWeight ρ a ε₀ N with hψdef
  have hgI := integrableOn_dzbar_cutoffMul hQ isOpen_D subset_rfl hkb hχ (isCompact_closedBall _ _)
    (hTsub.trans hbig) hχT (θ := fun z => -(2 * Q z)) (continuousOn_const.mul hQc).neg
  have hBi := hB a N hN hFw hFL hgI
  obtain ⟨h, hh, hhL, hae, hval⟩ := projectionRep hbE hBc hQc hFL
  -- (B) for `F − h`
  have hBi' : ∫ z in D, ‖F z - h z‖ ^ 2 * Real.exp (2 * ψ z - 2 * Q z) ≤
      4 * (κ * ∫ z in D, Real.exp (-(2 * Q z)) * ‖kb z‖ ^ 2) := by
    refine le_trans (le_of_eq ?_) (hBi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    · refine integral_congr_ae ?_
      filter_upwards [hae] with z hz
      rw [hz]
    · rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_D fun z _ => ?_)
        (hkbI.const_mul κ) (ae_restrict_of_forall_mem measurableSet_D fun z hz => ?_)
      · have : 0 < Δ (fun w => 2 * Q w) z / 4 := by
          rw [laplacian_two_mul hQ.1 ‹z ∈ D›]; have := hQ.2.1 z ‹z ∈ D›; positivity
        positivity
      · exact datum_bound hQ hpos hlip hL.le hC₀ (fun z => (hsc z).2) hδ hδL a hε₀.le hKc.le
          hχd hFd (fun z hz => hFd0 z (fun h' => hz (hTsub h'))) z hz
  -- (C) at `b`: `F = 0` and `ψ ≥ ε₀(N − 2δ)` near `b`
  have hψc : ContinuousOn ψ D :=
    (distWeight_locallyLipschitzOn hpos hlip hL hb hε₀.le).continuousOn
  have hnearb : ∀ x ∈ ball b.val (δ * ρ b / 2), x ∈ D ∧ F x = 0 ∧ ε₀ * (N - 2 * δ) ≤ ψ x := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have hxb : ‖x - b.val‖ ≤ δ * ρ b := by linarith [mul_pos hδ hρb]
    have hxD : x ∈ D := closedBall_scale_subset hpos hlip hb hδ.le hδL b
      (by rw [mem_closedBall, dist_eq_norm]; exact hxb)
    refine ⟨hxD, hF0 x ?_, ?_⟩
    · intro hxT
      rw [mem_closedBall, dist_eq_norm] at hxT
      have h1 : ‖a.val - b.val‖ ≤ ‖x - b.val‖ + ‖x - a.val‖ := by
        calc ‖a.val - b.val‖ = ‖(x - b.val) - (x - a.val)‖ := by congr 1; ring
          _ ≤ ‖x - b.val‖ + ‖x - a.val‖ := norm_sub_le _ _
      have h2 := mul_add δ (ρ a) (ρ b)
      linarith [mul_pos hδ hρa, mul_pos hδ hρb]
    · set x' : D := ⟨x, hxD⟩
      have hx' : ‖x'.val - b.val‖ ≤ δ * ρ b := hxb
      have hdb := (chainDist_le_of_near hpos hlip hL.le hδ.le hδL hx').2
      have htri := chainDist_triangle hpos b x' a
      rw [show x = x'.val from rfl, hψdef, distWeight_of_mem]
      exact mul_le_mul_of_nonneg_left (le_min (by linarith) (by linarith)) hε₀.le
  have hFhI := integrableOn_of_memLp_weighted hQc (hFL.sub hhL)
  have hψN : ∀ z, ψ z ≤ ε₀ * N := fun z =>
    (le_abs_self _).trans (abs_distWeight_le hpos hε₀.le hN z)
  have hW : IntegrableOn (fun z => ‖F z - h z‖ ^ 2 * Real.exp (2 * ψ z - 2 * Q z)) D := by
    refine Integrable.mono' (hFhI.const_mul (Real.exp (2 * (ε₀ * N)))) ?_
      (ae_restrict_of_forall_mem measurableSet_D fun z _ => ?_)
    · exact ((((hFC.continuousOn.sub hh.continuousOn).norm.pow 2).mul
        (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hψc).sub
          (continuousOn_const.mul hQc)))).aestronglyMeasurable measurableSet_D)
    · rw [Real.norm_of_nonneg (by positivity)]
      have : Real.exp (2 * ψ z - 2 * Q z) ≤
          Real.exp (2 * (ε₀ * N)) * Real.exp (-(2 * Q z)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hψN z])
      calc ‖F z - h z‖ ^ 2 * Real.exp (2 * ψ z - 2 * Q z)
          ≤ ‖F z - h z‖ ^ 2 * (Real.exp (2 * (ε₀ * N)) * Real.exp (-(2 * Q z))) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = Real.exp (2 * (ε₀ * N)) * (Real.exp (-(2 * Q z)) * ‖(F - h) z‖ ^ 2) := by
            simp only [Pi.sub_apply]; ring
  set c4 := Real.exp (-(2 * ε₀ * (N - 2 * δ))) with hc4
  have hCb' := localMean_scale hQ hpos hlip hL.le hb hc₀ (fun z => (hsc z).1) hδ hδL b hh
    (w := fun x => c4 * (‖F x - h x‖ ^ 2 * Real.exp (2 * ψ x - 2 * Q x)))
    (fun x hx => by
      obtain ⟨-, hFx, hψx⟩ := hnearb x hx
      rw [hFx, zero_sub, norm_neg]
      have : Real.exp (-(2 * Q x)) ≤ c4 * Real.exp (2 * ψ x - 2 * Q x) := by
        rw [hc4, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      calc ‖h x‖ ^ 2 * Real.exp (-(2 * Q x))
          ≤ ‖h x‖ ^ 2 * (c4 * Real.exp (2 * ψ x - 2 * Q x)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring)
    (fun x _ => by positivity) (hW.const_mul c4)
  set mb := ∫ x in D, Real.exp (-(2 * Q x)) * ‖kb x‖ ^ 2 with hmb
  have hmb0 : 0 ≤ mb := setIntegral_nonneg measurableSet_D fun x _ => by positivity
  rw [integral_const_mul] at hCb'
  have h₂ : ‖h b.val‖ ^ 2 * Real.exp (-(2 * Q b.val)) ≤
      c₂ / ρ b ^ 2 * Real.exp (-(ε₀ * N)) ^ 2 * mb := by
    refine hCb'.trans ?_
    have hc4' : c4 = Real.exp (4 * ε₀ * δ) * Real.exp (-(ε₀ * N)) ^ 2 := by
      rw [hc4, sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    calc α / ρ b ^ 2 * (c4 * ∫ x in D, ‖F x - h x‖ ^ 2 * Real.exp (2 * ψ x - 2 * Q x))
        ≤ α / ρ b ^ 2 * (c4 * (4 * (κ * mb))) := by gcongr
      _ = c₂ / ρ b ^ 2 * Real.exp (-(ε₀ * N)) ^ 2 * mb := by rw [hc4']; ring
  -- (C) at `a` on the half disk, against the cutoff mass
  have hχI : IntegrableOn (fun x => χ x * (Real.exp (-(2 * Q x)) * ‖kb x‖ ^ 2)) D := by
    refine Integrable.mono' hkbI ((hχ.continuous.continuousOn.mul
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hQc).neg).mul
        (hkb.continuousOn.norm.pow 2))).aestronglyMeasurable measurableSet_D)
      (ae_restrict_of_forall_mem measurableSet_D fun x _ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hχ01 x).1 (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (hχ01 x).2
  have hCa := localMean_scale hQ hpos hlip hL.le hb hc₀ (fun z => (hsc z).1) hδ hδL a hkb
    (w := fun x => χ x * (Real.exp (-(2 * Q x)) * ‖kb x‖ ^ 2))
    (fun x hx => by rw [hχ1 x (ball_subset_closedBall hx), one_mul, mul_comm])
    (fun x _ => mul_nonneg (hχ01 x).1 (by positivity)) hχI
  set Iχ := ∫ x in D, χ x * (Real.exp (-(2 * Q x)) * ‖kb x‖ ^ 2) with hIχ
  have hIχ0 : 0 ≤ Iχ := setIntegral_nonneg measurableSet_D fun x _ =>
    mul_nonneg (hχ01 x).1 (by positivity)
  -- reproduction at `b`: `h(b) = π⁻¹ ∫ χ |K_b|² e^{−2Q}`
  have hhb : h b.val = ((1 / Real.pi * Iχ : ℝ) : ℂ) := by
    rw [hval b, inner_weightedArea_eq hQc hkbe (memLp_weightedArea_iff.2 hFL).coeFn_toLp,
      ofReal_mul, hIχ, ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hFdef, cutoffMul]
    rw [show conj (kb x) * ((χ x : ℂ) * kb x) = (χ x : ℂ) * (conj (kb x) * kb x) by ring,
      Complex.conj_mul']
    push_cast; ring
  have hHb : ‖h b.val‖ = 1 / Real.pi * Iχ := by
    rw [hhb, norm_real, Real.norm_of_nonneg (by positivity)]
  have h₁ : ‖kb a.val‖ ^ 2 * Real.exp (-(2 * Q a.val)) ≤ c₁ / ρ a ^ 2 * ‖h b.val‖ := by
    refine hCa.trans (le_of_eq ?_)
    rw [hHb, show c₁ = α * Real.pi from rfl, hα]; field_simp
  have h₃ : mb * Real.exp (-(2 * Q b.val)) ≤ c₃ / ρ b ^ 2 := by
    have hmbK : mb = Real.pi * ‖K Q b‖ ^ 2 := by rw [hKb]; field_simp
    have hu := hup b
    have hu2 : (Real.exp (-Q b.val) * ‖K Q b‖) ^ 2 ≤ (Cu / ρ b) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hu 2
    rw [hmbK, show -(2 * Q b.val) = -Q b.val + -Q b.val by ring, Real.exp_add]
    calc Real.pi * ‖K Q b‖ ^ 2 * (Real.exp (-Q b.val) * Real.exp (-Q b.val))
        = Real.pi * (Real.exp (-Q b.val) * ‖K Q b‖) ^ 2 := by ring
      _ ≤ Real.pi * (Cu / ρ b) ^ 2 := mul_le_mul_of_nonneg_left hu2 Real.pi_pos.le
      _ = c₃ / ρ b ^ 2 := by ring
  have hfin := decay_algebra (by positivity) (norm_nonneg _) (Real.exp_pos _) hρa hρb
    (Real.exp_pos _).le (by positivity) h₁ h₂ h₃ (by positivity) (by positivity)
  have hBnorm : ‖weightedOpKernel Q 1 a b‖ =
      Real.sqrt (‖kb a.val‖ ^ 2 * Real.exp (-(2 * Q a.val)) * Real.exp (-(2 * Q b.val))) := by
    rw [weightedOpKernel_one_eq hbE hBc hkb hkbe a,
      show ‖kb a.val‖ ^ 2 * Real.exp (-(2 * Q a.val)) * Real.exp (-(2 * Q b.val)) =
        (Real.exp (-Q a.val) * Real.exp (-Q b.val) * ‖kb a.val‖) ^ 2 by
          rw [show -(2 * Q a.val) = -Q a.val + -Q a.val by ring,
            show -(2 * Q b.val) = -Q b.val + -Q b.val by ring, Real.exp_add, Real.exp_add]; ring,
      Real.sqrt_sq (by positivity)]
  have hX : Real.sqrt (Real.exp (-(ε₀ * N))) = Real.exp (-(ε₀ / 2 * N)) := by
    rw [show Real.exp (-(ε₀ * N)) = Real.exp (-(ε₀ / 2 * N)) ^ 2 by
      rw [sq, ← Real.exp_add]; ring_nf, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hBnorm]
  rw [hX] at hfin
  exact hfin

end AxlerZhengPaper.Analysis
