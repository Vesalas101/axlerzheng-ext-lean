import AxlerZhengPaper.Analysis.PeakTools
import AxlerZhengPaper.Analysis.HarmonicNormalization
import AxlerZhengPaper.Analysis.DecayFar

/-!
# The lower half of the diagonal estimate (6)

`diagonalLowerProof : W₀ Q → ScaleFor Q ρ → DiagonalLowerEstimate Q ρ` constructs a peak
function at each point, without a singular potential. For `a ∈ 𝔻` with `t = ρ(a)` and `R = δt`:

* harmonic normalization on `D(a, R)` gives `h` holomorphic with `Q ≤ Re h ≤ Q + C`;
* with a cutoff `χ` (one on `D(a, R/4)`), `F = χ e^h` and `g = ∂̄F/(ζ − a)`, the minimal solution
  `v` of `∂̄v = g` satisfies (B), and `‖g/√λ‖_ψ ≲ 1` since `|ζ − a| ≳ t` on the support of `g`;
* by the growth bound (G) of `Analysis/DistanceWeight.lean` with `M = 1`, `|ζ − a| ≲ t e^{ψ}`,
  so `f = F − (ζ − a)v` has `‖f‖ ≲ t`;
* `f` is holomorphic (Weyl), and equals `e^h − (ζ − a)v` near `a` with `v` holomorphic there, so
  `f(a) = e^{h(a)}`, `|f(a)| ≥ e^{Q(a)}`; reproduction gives `‖K_a‖ ≥ |f(a)|/‖f‖ ≳ e^{Q(a)}/t`.

No nearby lower bound from HLS is used.
-/

noncomputable section
open MeasureTheory Metric Complex Set Laplacian ChainDist ComplexConjugate
open scoped ContDiff InnerProductSpace

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ} {ρ : D → ℝ}

/-- A function on the disk that vanishes off a closed disk `T ⊆ 𝔻` of radius `s` and is bounded
by `c` on `T` has integral at most `c π s²`. -/
theorem setIntegral_D_le_of_closedBall {f : ℂ → ℝ} {p : ℂ} {s c : ℝ} (hs : 0 ≤ s)
    (hT : closedBall p s ⊆ D) (hf0 : ∀ x ∈ D, x ∉ closedBall p s → f x = 0)
    (hfc : ∀ x ∈ closedBall p s, ‖f x‖ ≤ c) :
    ∫ x in D, f x ≤ c * (Real.pi * s ^ 2) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_D hT
    (fun x hx => hf0 x hx.1 hx.2)]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hfc).trans (le_of_eq ?_)
  congr 1
  rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hs, ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- PAPER: Main Axler Zheng.tex:83-86 (a peak without a singular potential)
**The peak function.** There is `C` such that for every `a ∈ 𝔻` some `f` holomorphic on `𝔻`
has `|f(a)| ≥ e^{Q(a)}` and `∫_𝔻 |f|² e^{−2Q} ≤ C ρ(a)²` (Lebesgue measure). -/
theorem peak_exists (hQ : W₀ Q) (hρ : ScaleFor Q ρ) :
    ∃ Cpk : ℝ, 0 < Cpk ∧ ∀ a : D, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧
      IntegrableOn (fun x => Real.exp (-(2 * Q x)) * ‖f x‖ ^ 2) D ∧
      Real.exp (Q a.val) ≤ ‖f a.val‖ ∧
      ∫ x in D, Real.exp (-(2 * Q x)) * ‖f x‖ ^ 2 ≤ Cpk * ρ a ^ 2 := by
  obtain ⟨hpos, ⟨⟨L, hL, hlip⟩, hb, -⟩, c₀, C₀, hc₀, hC₀, hsc⟩ := id hρ
  have hQc : ContinuousOn Q D := hQ.1.continuousOn
  set δ := 1 / (2 * (L + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδL : δ * L ≤ 1 / 2 := by
    rw [hδdef, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set ε₀ := 1 / (6 * C₀) with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨Kc, hKc, hcut⟩ := exists_cutoff_fderiv_le (E := ℂ)
  obtain ⟨CG, hCG, hG⟩ := exp_neg_chainDist_le hpos hρ.2.1 hε₀ one_pos
  have hG1 : ∀ x e : D, x ≠ e →
      Real.exp (-(ε₀ * chainDist ρ x e)) ≤ CG * (ρ e / ‖x.val - e.val‖) := fun x e h => by
    simpa using hG x e h
  set C1 := δ ^ 2 / c₀ ^ 2 with hC1
  set κ := 8 * (2 * Kc) ^ 2 * C₀ ^ 2 * Real.exp (4 * ε₀ * δ) / δ ^ 2 with hκ
  set Kg := κ * (16 * Real.exp (2 * C1)) * (Real.pi * (3 / 8) ^ 2) with hKg
  set Cpk := 2 * (Real.exp (2 * C1) * (Real.pi * (3 / 8 * δ) ^ 2)) + 2 * CG ^ 2 * (4 * Kg)
    with hCpk
  refine ⟨Cpk, by positivity, fun a => ?_⟩
  have ht := hpos a
  set R := δ * ρ a with hRdef
  have hR : 0 < R := by positivity
  have hball : closedBall a.val R ⊆ D := closedBall_scale_subset hpos hlip hb hδ.le hδL a
  have hballo : ball a.val R ⊆ D := ball_subset_closedBall.trans hball
  -- harmonic normalization: `Q ≤ Re h ≤ Q + C1` on `D(a, R)`
  set A := 4 / (c₀ ^ 2 * ρ a ^ 2) with hAdef
  have hA : ∀ x ∈ ball a.val R, Δ Q x ≤ A := fun x hx =>
    laplacian_le_near hQ hpos hlip hL.le hb hc₀ (fun z => (hsc z).1) hδ.le hδL a x
      (ball_subset_closedBall hx)
  obtain ⟨h, hh, hbd⟩ := exists_harmonic_normalization hR (hQc.mono hball) (hQ.1.mono hballo)
    (fun x hx => (hQ.2.1 x (hballo hx)).le) hA
  have hAR : A / 4 * R ^ 2 = C1 := by rw [hAdef, hRdef, hC1]; field_simp
  have hRe : ∀ x ∈ ball a.val R, Q x ≤ (h x).re ∧ (h x).re ≤ Q x + C1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hbd x hx
    have hA0 : 0 ≤ A / 4 * ‖x - a.val‖ ^ 2 := by positivity
    constructor <;> nlinarith
  have hexpk : ∀ x ∈ ball a.val R,
      ‖cexp (h x)‖ ^ 2 * Real.exp (-(2 * Q x)) ≤ Real.exp (2 * C1) := by
    intro x hx
    rw [Complex.norm_exp, sq, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(hRe x hx).2])
  -- the cutoff and `F = χ e^h`
  obtain ⟨χ, hχ, hχ01, hχ1, hχT, hχd⟩ := hcut a.val (R / 2) (by positivity)
  set T := closedBall a.val (3 / 4 * (R / 2)) with hTdef
  have hTR : T ⊆ ball a.val R := closedBall_subset_ball (by linarith)
  have hk : DifferentiableOn ℂ (fun z => cexp (h z)) (ball a.val R) := hh.cexp
  obtain ⟨hFC, hFw, hFd, hFd0, hF0, hFcont⟩ :=
    cutoffMul_props isOpen_ball hballo hk hχ (isCompact_closedBall _ _) hTR hχT
  set F := cutoffMul χ (fun z => cexp (h z)) with hFdef
  have hχ1' : ∀ x ∈ ball a.val (R / 4), χ x = 1 := fun x hx =>
    hχ1 x (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
  have hdF0 : ∀ z ∈ ball a.val (R / 4), dzbar F z = 0 := fun z hz =>
    dzbar_cutoffMul_eq_zero isOpen_ball hχ1'
      (hk.mono (ball_subset_ball (by linarith))) hz
  -- the datum `g = ∂̄F/(ζ − a)`
  set g : ℂ → ℂ := fun z => dzbar F z / (z - a.val) with hgdef
  have hg0 : ∀ z, z ∉ T → g z = 0 := fun z hz => by simp [hgdef, hFd0 z hz]
  have hgbd : ∀ z ∈ D, ‖g z‖ ≤ ‖fderiv ℝ χ z‖ * ‖((4 / R : ℝ) : ℂ) * cexp (h z)‖ := by
    intro z hz
    by_cases hza : z ∈ ball a.val (R / 4)
    · rw [show g z = 0 by simp [hgdef, hdF0 z hza], norm_zero]; positivity
    · rw [mem_ball, dist_eq_norm, not_lt] at hza
      have hza0 : 0 < ‖z - a.val‖ := lt_of_lt_of_le (by positivity) hza
      rw [hgdef, norm_div, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_le_iff₀ hza0]
      calc ‖dzbar F z‖ ≤ ‖fderiv ℝ χ z‖ * ‖cexp (h z)‖ := hFd z hz
        _ = ‖fderiv ℝ χ z‖ * (4 / R * (R / 4) * ‖cexp (h z)‖) := by field_simp
        _ ≤ ‖fderiv ℝ χ z‖ * (4 / R * ‖z - a.val‖ * ‖cexp (h z)‖) := by gcongr
        _ = _ := by ring
  have hχd' : ∀ x, ‖fderiv ℝ χ x‖ ≤ 2 * Kc / (δ * ρ a) := fun x => by
    refine (hχd x).trans (le_of_eq ?_); rw [hRdef]; field_simp
  -- the weight `ψ = ε₀ min(d_ρ(·, a), N₀)`, with `N₀` large enough for (G) at `M = 1`
  set N₀ := max 0 (Real.log (2 / (CG * ρ a)) / ε₀) with hN₀def
  have hN₀ : 0 ≤ N₀ := le_max_left _ _
  have hN₀G : 2 ≤ CG * ρ a * Real.exp (ε₀ * N₀) := by
    have h1 : Real.log (2 / (CG * ρ a)) ≤ ε₀ * N₀ := by
      have := mul_le_mul_of_nonneg_left (le_max_right 0 (Real.log (2 / (CG * ρ a)) / ε₀))
        hε₀.le
      rwa [mul_div_cancel₀ _ hε₀.ne'] at this
    have h2 := Real.exp_le_exp.2 h1
    rw [Real.exp_log (by positivity), div_le_iff₀ (by positivity)] at h2
    linarith
  set ψ := distWeight ρ a ε₀ N₀ with hψdef
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z => by
    by_cases hz : z ∈ D
    · rw [show z = (⟨z, hz⟩ : D).val from rfl, hψdef, distWeight_of_mem]
      exact mul_nonneg hε₀.le (le_min (chainDist_nonneg hpos _ _) hN₀)
    · simp [hψdef, distWeight, hz]
  have hψN : ∀ z, ψ z ≤ ε₀ * N₀ := fun z =>
    (le_abs_self _).trans (abs_distWeight_le hpos hε₀.le hN₀ z)
  have hzaψ : ∀ z ∈ D, ‖z - a.val‖ ≤ CG * ρ a * Real.exp (ψ z) :=
    norm_sub_le_exp_distWeight hpos hCG hG1 a hN₀G
  -- the datum: pointwise bound by `Kd` on `T`
  have hΦ : ContDiffOn ℝ 2 (fun w => 2 * Q w) D := contDiffOn_const.mul hQ.1
  have hlam : ∀ z ∈ D, 0 < Δ (fun w => 2 * Q w) z := fun z hz => by
    rw [laplacian_two_mul hQ.1 hz]; have := hQ.2.1 z hz; positivity
  have hTD : T ⊆ D := hTR.trans hballo
  have hTbig : T ⊆ closedBall a.val (δ * ρ a) := closedBall_subset_closedBall (by linarith)
  set Kd := κ * (16 * Real.exp (2 * C1) / R ^ 2) with hKd
  have hdat : ∀ z ∈ D, ‖g z‖ ^ 2 / (Δ (fun w => 2 * Q w) z / 4) *
      Real.exp (2 * ψ z - 2 * Q z) ≤ T.indicator (fun _ => Kd) z := by
    intro z hz
    by_cases hzT : z ∈ T
    · rw [indicator_of_mem hzT]
      refine (datum_bound hQ hpos hlip hL.le hC₀ (fun z => (hsc z).2) hδ hδL a hε₀.le
        (by positivity : (0 : ℝ) ≤ 2 * Kc) hχd' hgbd
        (fun z hz => hg0 z (fun h' => hz (hTbig h'))) z hz).trans ?_
      have hzR : z ∈ ball a.val R := hTR hzT
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      have := hexpk z hzR
      calc κ * (Real.exp (-(2 * Q z)) * (4 / R * ‖cexp (h z)‖) ^ 2)
          = κ * ((4 / R) ^ 2 * (‖cexp (h z)‖ ^ 2 * Real.exp (-(2 * Q z)))) := by ring
        _ ≤ κ * ((4 / R) ^ 2 * Real.exp (2 * C1)) := by gcongr
        _ = Kd := by rw [hKd]; field_simp; ring
    · rw [indicator_of_notMem hzT, hg0 z hzT, norm_zero]; simp
  have hdat0 : ∀ z ∈ D, ∀ θ : ℝ, 0 ≤ ‖g z‖ ^ 2 / (Δ (fun w => 2 * Q w) z / 4) * Real.exp θ :=
    fun z hz θ => by have := hlam z hz; positivity
  have hmajI : IntegrableOn (T.indicator fun _ => Kd) D :=
    ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall).integrableOn
  have hgm : AEStronglyMeasurable g (volume.restrict D) :=
    (hFcont.aestronglyMeasurable measurableSet_D).div₀
      (continuous_id.sub continuous_const).aestronglyMeasurable
  have hlamc := continuousOn_laplacian_div_four isOpen_D hΦ
  have hgI : IntegrableOn (fun z => ‖g z‖ ^ 2 / (Δ (fun w => 2 * Q w) z / 4) *
      Real.exp (-(2 * Q z))) D := by
    refine Integrable.mono' hmajI (((hgm.norm.pow 2).div₀
      (hlamc.aestronglyMeasurable measurableSet_D)).mul
        ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hQc).neg).aestronglyMeasurable
          measurableSet_D)) (ae_restrict_of_forall_mem measurableSet_D fun z hz => ?_)
    rw [Real.norm_of_nonneg (hdat0 z hz _)]
    refine le_trans ?_ (hdat z hz)
    have := hlam z hz
    gcongr
    linarith [hψ0 z]
  -- the minimal solution `v` and the estimate (B)
  obtain ⟨v, hv, hvi, -, horth⟩ := exists_hasWeakDbar_weighted isOpen_D hΦ hlam hgm hgI
  have hψz : ∀ᵐ z ∂volume.restrict D, ‖dz (fun w => (ψ w : ℂ)) z‖ ≤
      Real.sqrt (Δ (fun w => 2 * Q w) z / 4) / 2 :=
    ae_restrict_of_forall_mem measurableSet_D fun z hz =>
      norm_dz_distWeight_le_sqrt hQ hpos hlip hL hb hC₀ (fun z => (hsc z).2) a N₀ ⟨z, hz⟩
  have htw := integral_norm_sq_mul_exp_le isOpen_D hΦ hlam hv hvi horth hgI
    (distWeight_locallyLipschitzOn hpos hlip hL hb hε₀.le)
    (fun z _ => abs_distWeight_le hpos hε₀.le hN₀ z) hψz
  have hdatI : ∫ z in D, ‖g z‖ ^ 2 / (Δ (fun w => 2 * Q w) z / 4) *
      Real.exp (2 * ψ z - 2 * Q z) ≤ Kg := by
    refine (setIntegral_D_le_of_closedBall (c := Kd) (by positivity) hTD
      (fun x _ hx => by rw [hg0 x hx]; simp) (fun x hx => ?_)).trans (le_of_eq ?_)
    · rw [Real.norm_of_nonneg (hdat0 x (hTD hx) _)]
      have := hdat x (hTD hx)
      rwa [indicator_of_mem hx] at this
    · rw [hKd, hKg]; field_simp; ring
  have hv4 : ∫ z in D, ‖v z‖ ^ 2 * Real.exp (2 * ψ z - 2 * Q z) ≤ 4 * Kg := by linarith
  -- `f₀ = F − (ζ − a)v` is weakly `∂̄`-closed, hence (Weyl) equal a.e. to a holomorphic `f`
  have hga : ∀ z, (z - a.val) * g z = dzbar F z := fun z => by
    by_cases hz : z = a.val
    · subst hz; rw [hdF0 _ (mem_ball_self (by positivity))]; simp
    · rw [hgdef]; field_simp [sub_ne_zero.2 hz]
  have hv' : HasWeakDbar D (fun z => (z - a.val) * v z) (dzbar F) := by
    have := hv.mul_sub_const isOpen_D a.val
    simp only [hga] at this
    exact this
  obtain ⟨f, hf, hff⟩ := (hFw.sub hv').exists_differentiableOn_ae_eq isOpen_D
  -- near `a`, `v` is holomorphic, so `f(a) = e^{h(a)}`
  set B := ball a.val (R / 4) with hBdef
  have hBR : B ⊆ ball a.val R := ball_subset_ball (by linarith)
  have hBD : B ⊆ D := hBR.trans hballo
  have hvB : HasWeakDbar B v 0 :=
    hv.restrict_zero hBD (fun z hz => by simp [hgdef, hdF0 z hz])
  obtain ⟨v1, hv1, hvv1⟩ := hvB.exists_differentiableOn_ae_eq isOpen_ball
  have hfa : f a.val = cexp (h a.val) := by
    have hae : f =ᵐ[volume.restrict B] fun z => cexp (h z) - (z - a.val) * v1 z := by
      have h1 : (fun z => F z - (z - a.val) * v z) =ᵐ[volume.restrict B] f :=
        ae_restrict_of_ae_restrict_of_subset hBD hff
      filter_upwards [h1, hvv1, ae_restrict_mem measurableSet_ball] with z hz1 hz2 hzB
      rw [← hz1, hz2]
      simp [hFdef, cutoffMul, hχ1' z hzB]
    have hEq := Measure.eqOn_open_of_ae_eq hae isOpen_ball (hf.continuousOn.mono hBD)
      ((hk.mono hBR).continuousOn.sub
        (((continuous_id.sub continuous_const).continuousOn).mul hv1.continuousOn))
      (mem_ball_self (by positivity : (0 : ℝ) < R / 4))
    simpa using hEq
  -- pointwise bound for `e^{−2Q}|f₀|²`
  have hpt : ∀ z ∈ D, Real.exp (-(2 * Q z)) * ‖F z - (z - a.val) * v z‖ ^ 2 ≤
      2 * T.indicator (fun _ => Real.exp (2 * C1)) z +
        2 * (CG ^ 2 * ρ a ^ 2) * (‖v z‖ ^ 2 * Real.exp (2 * ψ z - 2 * Q z)) := by
    intro z hz
    have hω := Real.exp_pos (-(2 * Q z))
    have hF : Real.exp (-(2 * Q z)) * ‖F z‖ ^ 2 ≤ T.indicator (fun _ => Real.exp (2 * C1)) z := by
      by_cases hzT : z ∈ T
      · rw [indicator_of_mem hzT]
        have hχz : ‖F z‖ ≤ ‖cexp (h z)‖ := by
          rw [hFdef, cutoffMul, norm_mul, norm_real, Real.norm_of_nonneg (hχ01 z).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 z).2
        have := hexpk z (hTR hzT)
        calc _ ≤ Real.exp (-(2 * Q z)) * ‖cexp (h z)‖ ^ 2 := by gcongr
          _ ≤ _ := by linarith only [this]
      · rw [indicator_of_notMem hzT, hF0 z hzT]; simp
    have hza := hzaψ z hz
    have he2 : Real.exp (ψ z) ^ 2 = Real.exp (2 * ψ z) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hzv : ‖(z - a.val) * v z‖ ^ 2 ≤ CG ^ 2 * ρ a ^ 2 * (‖v z‖ ^ 2 * Real.exp (2 * ψ z)) := by
      rw [norm_mul, mul_pow]
      calc ‖z - a.val‖ ^ 2 * ‖v z‖ ^ 2 ≤ (CG * ρ a * Real.exp (ψ z)) ^ 2 * ‖v z‖ ^ 2 := by
            gcongr
        _ = _ := by rw [mul_pow, mul_pow, he2]; ring
    have hsub : ‖F z - (z - a.val) * v z‖ ^ 2 ≤
        2 * ‖F z‖ ^ 2 + 2 * ‖(z - a.val) * v z‖ ^ 2 := by
      have h1 := norm_sub_le (F z) ((z - a.val) * v z)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : 2 * ‖F z‖ ^ 2 + 2 * ‖(z - a.val) * v z‖ ^ 2 - (‖F z‖ + ‖(z - a.val) * v z‖) ^ 2
          = (‖F z‖ - ‖(z - a.val) * v z‖) ^ 2 := by ring
      linarith only [h2, h3, sq_nonneg (‖F z‖ - ‖(z - a.val) * v z‖)]
    have hexp2 : Real.exp (2 * ψ z - 2 * Q z) = Real.exp (2 * ψ z) * Real.exp (-(2 * Q z)) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    calc Real.exp (-(2 * Q z)) * ‖F z - (z - a.val) * v z‖ ^ 2
        ≤ Real.exp (-(2 * Q z)) * (2 * ‖F z‖ ^ 2 +
            2 * (CG ^ 2 * ρ a ^ 2 * (‖v z‖ ^ 2 * Real.exp (2 * ψ z)))) := by
          gcongr; linarith only [hsub, hzv]
      _ = 2 * (Real.exp (-(2 * Q z)) * ‖F z‖ ^ 2) +
            2 * (CG ^ 2 * ρ a ^ 2) * (‖v z‖ ^ 2 * Real.exp (2 * ψ z - 2 * Q z)) := by
          rw [hexp2]; ring
      _ ≤ _ := by linarith only [hF]
  -- integrability and the norm bound
  have hψc : ContinuousOn ψ D :=
    (distWeight_locallyLipschitzOn hpos hlip hL hb hε₀.le).continuousOn
  have hvψI : IntegrableOn (fun z => ‖v z‖ ^ 2 * Real.exp (2 * ψ z - 2 * Q z)) D := by
    refine Integrable.mono' (hvi.const_mul (Real.exp (2 * (ε₀ * N₀))))
      ((hv.1.aestronglyMeasurable.norm.pow 2).mul
        ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hψc).sub
          (continuousOn_const.mul hQc))).aestronglyMeasurable measurableSet_D))
      (ae_restrict_of_forall_mem measurableSet_D fun z hz => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖v z‖ ^ 2 * Real.exp (2 * ψ z - 2 * Q z)
        = Real.exp (2 * ψ z) * (‖v z‖ ^ 2 * Real.exp (-(2 * Q z))) := by
          rw [show 2 * ψ z - 2 * Q z = 2 * ψ z + -(2 * Q z) by ring, Real.exp_add]; ring
      _ ≤ Real.exp (2 * (ε₀ * N₀)) * (‖v z‖ ^ 2 * Real.exp (-(2 * Q z))) := by
          gcongr; exact hψN z
  have hTI : IntegrableOn (T.indicator fun _ => Real.exp (2 * C1)) D :=
    ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall).integrableOn
  have hRHS : IntegrableOn (fun z => 2 * T.indicator (fun _ => Real.exp (2 * C1)) z +
      2 * (CG ^ 2 * ρ a ^ 2) * (‖v z‖ ^ 2 * Real.exp (2 * ψ z - 2 * Q z))) D :=
    (hTI.const_mul 2).add (hvψI.const_mul _)
  have hbound : ∀ᵐ z ∂volume.restrict D, Real.exp (-(2 * Q z)) * ‖f z‖ ^ 2 ≤
      2 * T.indicator (fun _ => Real.exp (2 * C1)) z +
        2 * (CG ^ 2 * ρ a ^ 2) * (‖v z‖ ^ 2 * Real.exp (2 * ψ z - 2 * Q z)) := by
    filter_upwards [hff, ae_restrict_mem measurableSet_D] with z h1 hz
    rw [← h1]; exact hpt z hz
  have hfm : AEStronglyMeasurable (fun z => Real.exp (-(2 * Q z)) * ‖f z‖ ^ 2)
      (volume.restrict D) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hQc).neg).mul
      (hf.continuousOn.norm.pow 2)).aestronglyMeasurable measurableSet_D
  have hfI : IntegrableOn (fun z => Real.exp (-(2 * Q z)) * ‖f z‖ ^ 2) D :=
    Integrable.mono' hRHS hfm
      (hbound.mono fun z hz => by rw [Real.norm_of_nonneg (by positivity)]; exact hz)
  refine ⟨f, hf, hfI, ?_, ?_⟩
  · rw [hfa, Complex.norm_exp]
    exact Real.exp_le_exp.2 (hRe a.val (mem_ball_self hR)).1
  have hind : ∫ x in D, T.indicator (fun _ => Real.exp (2 * C1)) x ≤
      Real.exp (2 * C1) * (Real.pi * (3 / 4 * (R / 2)) ^ 2) :=
    setIntegral_D_le_of_closedBall (by positivity) hTD
      (fun x _ hx => indicator_of_notMem hx _)
      (fun x hx => by rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity)])
  calc ∫ x in D, Real.exp (-(2 * Q x)) * ‖f x‖ ^ 2
      ≤ ∫ x in D, (2 * T.indicator (fun _ => Real.exp (2 * C1)) x +
          2 * (CG ^ 2 * ρ a ^ 2) * (‖v x‖ ^ 2 * Real.exp (2 * ψ x - 2 * Q x))) :=
        integral_mono_ae hfI hRHS hbound
    _ = 2 * (∫ x in D, T.indicator (fun _ => Real.exp (2 * C1)) x) +
          2 * (CG ^ 2 * ρ a ^ 2) * ∫ x in D, ‖v x‖ ^ 2 * Real.exp (2 * ψ x - 2 * Q x) := by
        rw [integral_add (hTI.const_mul 2) (hvψI.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (Real.exp (2 * C1) * (Real.pi * (3 / 4 * (R / 2)) ^ 2)) +
          2 * (CG ^ 2 * ρ a ^ 2) * (4 * Kg) := by gcongr
    _ = Cpk * ρ a ^ 2 := by rw [hCpk, hRdef]; ring

/-- PAPER: Main Axler Zheng.tex:83-86 (lower inequality in (6))
**The lower half of the diagonal estimate (6)**: `c/ρ(z) ≤ e^{−Q(z)}‖K_z‖`. The peak `f` of
`peak_exists` has `|f(a)| ≥ e^{Q(a)}` and `‖f‖ ≤ √(C/π) ρ(a)`; reproduction and Cauchy–Schwarz give
`e^{Q(a)} ≤ |⟨K_a, f⟩| ≤ ‖K_a‖ ‖f‖`. -/
theorem diagonalLowerProof (hQ : W₀ Q) (hρ : ScaleFor Q ρ) : DiagonalLowerEstimate Q ρ := by
  obtain ⟨Cpk, hCpk, hpk⟩ := peak_exists hQ hρ
  have hpos := hρ.1
  have hQc : ContinuousOn Q D := hQ.1.continuousOn
  obtain ⟨Cb, hCb, hbE⟩ := bergmanPointwiseBound hQ ρ hρ
  have hBc : Continuous (fun z : D => Cb / ρ z / Real.exp (-Q z.val)) :=
    (continuous_const.div (scaleContinuous hρ.2.1) (fun z => (hpos z).ne')).div
      (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg)
      (fun z => (Real.exp_pos _).ne')
  set s := Real.sqrt (Cpk / Real.pi) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  refine ⟨1 / s, by positivity, fun a => ?_⟩
  obtain ⟨f, hf, hfI, hfa, hfn⟩ := hpk a
  have ht := hpos a
  have hfm : AEStronglyMeasurable f (volume.restrict D) :=
    hf.continuousOn.aestronglyMeasurable measurableSet_D
  have hfL : MemLp f 2 (weightedMeasure volume D fun z => Real.exp (-(2 * Q z))) :=
    (memLp_two_weightedMeasure_iff measurableSet_D
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hQc).neg).aemeasurable
        measurableSet_D) (fun x _ => Real.exp_pos _) hfm).2 hfI
  have hfW := memLp_weightedArea_iff.2 hfL
  set fe : H Q := ⟨hfW.toLp f, f, hf, hfW.coeFn_toLp⟩
  have hrep := bergmanKernelSpec hbE hBc fe f hf hfW.coeFn_toLp a
  have hnorm : ‖fe‖ ^ 2 = 1 / Real.pi * ∫ x in D, Real.exp (-(2 * Q x)) * ‖f x‖ ^ 2 :=
    norm_sq_weightedArea_eq hQc hfW.coeFn_toLp
  have hCS : ‖f a.val‖ ≤ ‖K Q a‖ * ‖fe‖ := by
    rw [← hrep]; exact norm_inner_le_norm _ _
  have hfe2 : ‖fe‖ ^ 2 ≤ (s * ρ a) ^ 2 := by
    rw [hnorm, mul_pow, hsdef, Real.sq_sqrt (by positivity)]
    calc 1 / Real.pi * ∫ x in D, Real.exp (-(2 * Q x)) * ‖f x‖ ^ 2
        ≤ 1 / Real.pi * (Cpk * ρ a ^ 2) := by gcongr
      _ = Cpk / Real.pi * ρ a ^ 2 := by ring
  have hfe : ‖fe‖ ≤ s * ρ a := by nlinarith only [hfe2, norm_nonneg fe, mul_pos hs ht]
  have hK : Real.exp (Q a.val) ≤ ‖K Q a‖ * (s * ρ a) :=
    hfa.trans (hCS.trans (by gcongr))
  have hee : Real.exp (-Q a.val) * Real.exp (Q a.val) = 1 := by
    rw [← Real.exp_add]; simp
  rw [div_div, div_le_iff₀ (by positivity)]
  have hE := Real.exp_pos (-Q a.val)
  calc (1 : ℝ) = Real.exp (-Q a.val) * Real.exp (Q a.val) := hee.symm
    _ ≤ Real.exp (-Q a.val) * (‖K Q a‖ * (s * ρ a)) := by gcongr
    _ = _ := by ring

/-- PAPER: Main Axler Zheng.tex:83-86
**The diagonal estimate (6)**, both halves, from `W₀ Q` and `ScaleFor Q ρ`. -/
theorem diagonalEstimateProof (hQ : W₀ Q) (hρ : ScaleFor Q ρ) : DiagonalEstimate Q ρ :=
  ⟨diagonalLowerProof hQ hρ, diagonalUpperEstimate hQ hρ⟩

end AxlerZhengPaper.Analysis
