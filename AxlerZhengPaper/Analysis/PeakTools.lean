import AxlerZhengPaper.Analysis.KernelEstimateTools
import AxlerZhengPaper.Analysis.WeylDbar

/-!
# Tools for the peak function (lower half of (6))

* `Complex.HasWeakDbar.mul_sub_const`: if `∂̄v = g` weakly then `∂̄((z − a)v) = (z − a)g`.
* `Complex.HasWeakDbar.restrict_zero`: a weak solution with datum vanishing on an open subset is
  weakly `∂̄`-closed there.
* `dzbar_cutoffMul_eq_zero`: where the cutoff is identically one, `∂̄(χ k) = ∂̄k = 0`.
* `norm_sub_le_exp_distWeight`: (G) with `M = 1` in the form `|z − a| ≤ C ρ(a) e^{ψ(z)}` for the
  truncated distance weight, provided the truncation level is large.
-/

noncomputable section
open MeasureTheory Metric Complex Set ChainDist
open scoped ContDiff Topology

namespace Complex

/-- PAPER: Main Axler Zheng.tex:83-86 (`f = F − (ζ − a)v` solves `∂̄f = 0`) -/
theorem HasWeakDbar.mul_sub_const {Ω : Set ℂ} (hΩ : IsOpen Ω) {v g : ℂ → ℂ}
    (hv : HasWeakDbar Ω v g) (a : ℂ) :
    HasWeakDbar Ω (fun z => (z - a) * v z) (fun z => (z - a) * g z) := by
  have hc : Continuous fun z : ℂ => z - a := continuous_id.sub continuous_const
  refine ⟨hv.1.continuousOn_mul hc.continuousOn hΩ.isLocallyClosed,
    hv.2.1.continuousOn_mul hc.continuousOn hΩ.isLocallyClosed, fun φ hφ hφc hφΩ => ?_⟩
  set ψ : ℂ → ℂ := fun z => (z - a) * φ z with hψ
  have hlin : ContDiff ℝ ∞ (fun z : ℂ => z - a) := contDiff_id.sub contDiff_const
  have hψs : ContDiff ℝ ∞ ψ := hlin.mul hφ
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψΩ : tsupport ψ ⊆ Ω := (tsupport_mul_subset_right).trans hφΩ
  have hdz : ∀ z, dzbar ψ z = (z - a) * dzbar φ z := fun z => by
    have hd : DifferentiableAt ℂ (fun z : ℂ => z - a) z := differentiableAt_id.sub_const a
    rw [hψ, dzbar_mul (hd.restrictScalars ℝ) ((hφ.differentiable (by simp)) z),
      dzbar_eq_zero_of_differentiableAt hd, zero_mul, zero_add]
  have h := hv.2.2 ψ hψs hψc hψΩ
  simp_rw [hdz] at h
  calc ∫ z, (z - a) * v z * dzbar φ z = ∫ z, v z * ((z - a) * dzbar φ z) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
    _ = -∫ z, g z * ψ z := h
    _ = -∫ z, (z - a) * g z * φ z := by
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [hψ]; ring)

/-- PAPER: Main Axler Zheng.tex:83-86 (`v` is holomorphic near `a`) -/
theorem HasWeakDbar.restrict_zero {Ω Ω' : Set ℂ} {v g : ℂ → ℂ} (hv : HasWeakDbar Ω v g)
    (hΩ' : Ω' ⊆ Ω) (hg : ∀ z ∈ Ω', g z = 0) : HasWeakDbar Ω' v 0 := by
  refine ⟨hv.1.mono_set hΩ', (integrable_zero ℂ ℂ volume).locallyIntegrable.locallyIntegrableOn _,
    fun φ hφ hφc hφΩ => ?_⟩
  rw [hv.2.2 φ hφ hφc (hφΩ.trans hΩ')]
  have : ∀ z, g z * φ z = 0 := fun z => by
    by_cases hz : z ∈ Ω'
    · rw [hg z hz, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hφΩ h)), mul_zero]
  simp [this]

end Complex

namespace AxlerZhengPaper.Analysis

variable {Q : ℂ → ℝ} {ρ : D → ℝ}

/-- Where the cutoff is identically one near `z`, `∂̄(χ k)(z) = ∂̄k(z) = 0`. -/
theorem dzbar_cutoffMul_eq_zero {χ : ℂ → ℝ} {k : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hχ1 : ∀ x ∈ V, χ x = 1) (hk : DifferentiableOn ℂ k V) {z : ℂ} (hz : z ∈ V) :
    dzbar (cutoffMul χ k) z = 0 := by
  have hev : cutoffMul χ k =ᶠ[𝓝 z] k := by
    filter_upwards [hV.mem_nhds hz] with x hx
    simp [cutoffMul, hχ1 x hx]
  have : dzbar (cutoffMul χ k) z = dzbar k z := by
    simp only [dzbar, hev.fderiv_eq]
  rw [this, dzbar_eq_zero_of_differentiableAt (hk.differentiableAt (hV.mem_nhds hz))]

/-- PAPER: Main Axler Zheng.tex:83-86 (the growth bound (G) with `M = 1`)
If `e^{−ε d_ρ(x, e)} ≤ C ρ(e)/|x − e|` for distinct points and the truncation level `N` satisfies
`2 ≤ C ρ(a) e^{εN}`, then `|z − a| ≤ C ρ(a) e^{ψ(z)}` on the disk, `ψ = ε min(d_ρ(·, a), N)`. -/
theorem norm_sub_le_exp_distWeight (hpos : ∀ z, 0 < ρ z) {ε C : ℝ} (hC : 0 < C)
    (hG : ∀ x e : D, x ≠ e → Real.exp (-(ε * chainDist ρ x e)) ≤ C * (ρ e / ‖x.val - e.val‖))
    (a : D) {N : ℝ} (hN : 2 ≤ C * ρ a * Real.exp (ε * N)) (z : ℂ) (hz : z ∈ D) :
    ‖z - a.val‖ ≤ C * ρ a * Real.exp (distWeight ρ a ε N z) := by
  set z' : D := ⟨z, hz⟩
  have hρa := hpos a
  rw [show z = z'.val from rfl, distWeight_of_mem]
  by_cases hza : z' = a
  · rw [hza, sub_self, norm_zero]; positivity
  have ht : 0 < ‖z'.val - a.val‖ := by
    rw [norm_pos_iff, sub_ne_zero]; exact fun h => hza (Subtype.ext h)
  have h2 : ‖z'.val - a.val‖ < 2 := by
    have := norm_sub_le z'.val a.val
    linarith [norm_lt_one_of_D z', norm_lt_one_of_D a]
  rcases le_total (chainDist ρ z' a) N with hd | hd
  · rw [min_eq_left hd]
    have h := hG z' a hza
    rw [mul_div_assoc', le_div_iff₀ ht] at h
    have he : Real.exp (-(ε * chainDist ρ z' a)) * Real.exp (ε * chainDist ρ z' a) = 1 := by
      rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right h (Real.exp_pos (ε * chainDist ρ z' a)).le
    calc ‖z'.val - a.val‖ = Real.exp (-(ε * chainDist ρ z' a)) * ‖z'.val - a.val‖ *
          Real.exp (ε * chainDist ρ z' a) := by rw [mul_right_comm, he, one_mul]
      _ ≤ C * ρ a * Real.exp (ε * chainDist ρ z' a) := this
  · rw [min_eq_right hd]
    linarith

end AxlerZhengPaper.Analysis
