import AxlerZhengPaper.Analysis.DbarIntegrationByParts

/-!
# Weighted integration by parts for ∂̄

For a real weight `Φ` on an open set `Ω ⊆ ℂ`, the formal adjoint of `∂/∂z̄` in
`L²(Ω, e^{−Φ} dA)` is `D v = −∂v/∂z + (∂Φ/∂z) v`. With `⟨f, g⟩_Φ = ∫ f · conj g · e^{−Φ}`
against Lebesgue measure, this file proves:

* `integral_dzbar_mul_conj_weight`: `⟨∂u/∂z̄, v⟩_Φ = ⟨u, D v⟩_Φ` for `Φ, u` of class `C¹` on
  `Ω` and `v` of class `C¹` with compact support in `Ω`;
* `integral_norm_dbarAdjoint_sq`: the coercive identity
  `‖D v‖²_Φ = ‖∂v/∂z̄‖²_Φ + ∫ (ΔΦ/4) |v|² e^{−Φ}` for `Φ` of class `C²` on `Ω` and `v` of
  class `C²` with compact support in `Ω`.
-/

open MeasureTheory Set Filter ComplexConjugate InnerProductSpace Laplacian

namespace Complex

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The formal adjoint `D v = −∂v/∂z + (∂Φ/∂z) v` of `∂/∂z̄` for the weight `e^{−Φ}`. -/
noncomputable def dbarAdjoint (Φ : ℂ → ℝ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  -dz v z + dz (fun w => (Φ w : ℂ)) z * v z

variable {Ω : Set ℂ} {Φ : ℂ → ℝ}

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`D v` vanishes off the closed support of `v`. -/
theorem dbarAdjoint_eq_zero_of_notMem_tsupport {v : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport v) :
    dbarAdjoint Φ v z = 0 := by
  simp [dbarAdjoint, dz_eq_zero_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport hz]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The closed support of `∂v/∂z̄` lies in that of `v`. -/
theorem tsupport_dzbar_subset (v : ℂ → ℂ) : tsupport (dzbar v) ⊆ tsupport v :=
  closure_minimal (fun _ hz => by_contra fun h => hz (dzbar_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport v)

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The closed support of `D v` lies in that of `v`. -/
theorem tsupport_dbarAdjoint_subset (v : ℂ → ℂ) : tsupport (dbarAdjoint Φ v) ⊆ tsupport v :=
  closure_minimal (fun _ hz => by_contra fun h => hz (dbarAdjoint_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport v)

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`D` loses one derivative. -/
theorem _root_.ContDiffOn.dbarAdjoint {n : WithTop ℕ∞} (hΩ : IsOpen Ω)
    (hΦ : ContDiffOn ℝ (n + 1) Φ Ω) {v : ℂ → ℂ} (hv : ContDiffOn ℝ (n + 1) v Ω) :
    ContDiffOn ℝ n (dbarAdjoint Φ v) Ω := by
  have hΦc : ContDiffOn ℝ (n + 1) (fun w => (Φ w : ℂ)) Ω :=
    ofRealCLM.contDiff.comp_contDiffOn hΦ
  exact (hv.dz hΩ).neg.add ((hΦc.dz hΩ).mul (hv.of_le le_self_add))

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂/∂z̄` of `conj(v) e^{−Φ}` is `−conj(D v) e^{−Φ}`. -/
theorem dzbar_conj_mul_cexp_neg (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 1 Φ Ω) {v : ℂ → ℂ}
    (hv : ContDiffOn ℝ 1 v Ω) {z : ℂ} (hz : z ∈ Ω) :
    dzbar (fun w => conj (v w) * cexp (-(Φ w : ℂ))) z =
      -(conj (dbarAdjoint Φ v z) * cexp (-(Φ z : ℂ))) := by
  have hΦc : ContDiffOn ℝ 1 (fun w => (Φ w : ℂ)) Ω := ofRealCLM.contDiff.comp_contDiffOn hΦ
  have hvd : DifferentiableAt ℝ v z :=
    (hv.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz)
  have hΦd : DifferentiableAt ℝ (fun w => (Φ w : ℂ)) z :=
    (hΦc.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz)
  have hcd : DifferentiableAt ℝ (fun w => conj (v w)) z :=
    (conjCLE.differentiable (v z)).comp z hvd
  have hnd : DifferentiableAt ℝ (fun w => -(Φ w : ℂ)) z := hΦd.neg
  rw [dzbar_mul hcd hnd.cexp, dzbar_conj, dzbar_cexp hnd, dzbar_neg, dzbar_ofReal]
  simp only [dbarAdjoint, map_add, map_neg, map_mul]
  ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Additivity of `D`. -/
theorem dbarAdjoint_add {v w : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z)
    (hw : DifferentiableAt ℝ w z) :
    dbarAdjoint Φ (fun x => v x + w x) z = dbarAdjoint Φ v z + dbarAdjoint Φ w z := by
  simp only [dbarAdjoint, dz_add hv hw]; ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Homogeneity of `D`. -/
theorem dbarAdjoint_const_mul {v : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z) (c : ℂ) :
    dbarAdjoint Φ (fun x => c * v x) z = c * dbarAdjoint Φ v z := by
  have h : dz (fun x => c * v x) z = c * dz v z := by
    have e : (fun x => c * v x) = c • v := rfl
    rw [e, dz, dz, fderiv_const_smul hv c]
    simp only [smul_apply, smul_eq_mul]; ring
  simp only [dbarAdjoint, h]; ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Weighted integration by parts: `⟨∂u/∂z̄, v⟩_Φ = ⟨u, D v⟩_Φ` in `L²(e^{−Φ})`. -/
theorem integral_dzbar_mul_conj_weight (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 1 Φ Ω)
    {u v : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω)
    (hvc : HasCompactSupport v) (hvΩ : tsupport v ⊆ Ω) :
    ∫ z, dzbar u z * conj (v z) * (Real.exp (-Φ z) : ℂ) =
      ∫ z, u z * conj (dbarAdjoint Φ v z) * (Real.exp (-Φ z) : ℂ) := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun z => conj (v z) * cexp (-(Φ z : ℂ)) := ⟨_, rfl⟩
  have hΦc : ContDiffOn ℝ 1 (fun w => (Φ w : ℂ)) Ω := ofRealCLM.contDiff.comp_contDiffOn hΦ
  have hgsub : tsupport g ⊆ tsupport v :=
    closure_minimal (fun z hz => subset_tsupport v fun h => hz (by simp [hg, h]))
      (isClosed_tsupport v)
  have hgc : HasCompactSupport g := IsCompact.of_isClosed_subset hvc (isClosed_tsupport g) hgsub
  have hgC : ContDiffOn ℝ 1 g Ω := by
    rw [hg]
    exact (conjCLE.contDiff.comp_contDiffOn hv).mul hΦc.neg.cexp
  have key := integral_dzbar_mul hΩ hu hgC hgc (hgsub.trans hvΩ)
  have hd : ∀ z, dzbar g z = -(conj (dbarAdjoint Φ v z) * cexp (-(Φ z : ℂ))) := by
    intro z
    by_cases hz : z ∈ Ω
    · rw [hg]; exact dzbar_conj_mul_cexp_neg hΩ hΦ hv hz
    · have hz' : z ∉ tsupport v := fun h => hz (hvΩ h)
      rw [dzbar_eq_zero_of_notMem_tsupport (fun h => hz' (hgsub h)),
        dbarAdjoint_eq_zero_of_notMem_tsupport hz']
      simp
  calc ∫ z, dzbar u z * conj (v z) * (Real.exp (-Φ z) : ℂ) = ∫ z, dzbar u z * g z := by
        congr 1; funext z; rw [hg]; push_cast; ring
    _ = -∫ z, u z * dzbar g z := key
    _ = ∫ z, u z * conj (dbarAdjoint Φ v z) * (Real.exp (-Φ z) : ℂ) := by
        rw [← integral_neg]; congr 1; funext z; rw [hd z]; push_cast; ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Commutator `∂̄ D v = D ∂̄v + Φ_zz̄ v`, with `Φ_zz̄ = ΔΦ/4`. -/
theorem dzbar_dbarAdjoint {v : ℂ → ℂ} {z : ℂ} (hΩ : IsOpen Ω) (hz : z ∈ Ω)
    (hΦ : ContDiffOn ℝ 2 Φ Ω) (hv : ContDiffOn ℝ 2 v Ω) :
    dzbar (dbarAdjoint Φ v) z = dbarAdjoint Φ (dzbar v) z + ((Δ Φ z / 4 : ℝ) : ℂ) * v z := by
  have hn := hΩ.mem_nhds hz
  have hΦc : ContDiffOn ℝ 2 (fun w => (Φ w : ℂ)) Ω := ofRealCLM.contDiff.comp_contDiffOn hΦ
  have h11 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  have hv1 : ContDiffOn ℝ 1 (dz v) Ω := (h11 ▸ hv).dz hΩ
  have hΦ1 : ContDiffOn ℝ 1 (dz fun w => (Φ w : ℂ)) Ω := (h11 ▸ hΦc).dz hΩ
  have hvd : DifferentiableAt ℝ v z :=
    ((hv.differentiableOn two_ne_zero) z hz).differentiableAt hn
  have hdvd : DifferentiableAt ℝ (fun w => -dz v w) z :=
    (((hv1.differentiableOn one_ne_zero) z hz).differentiableAt hn).neg
  have hdΦd : DifferentiableAt ℝ (dz fun w => (Φ w : ℂ)) z :=
    ((hΦ1.differentiableOn one_ne_zero) z hz).differentiableAt hn
  have hcomm : dzbar (dz v) z = dz (dzbar v) z := by
    rw [dzbar_dz_eq_laplacian (hv.contDiffAt hn), dz_dzbar_eq_laplacian (hv.contDiffAt hn)]
  have hlam := dzbar_dz_ofReal (hΦ.contDiffAt hn)
  have e : dbarAdjoint Φ v = fun w => -dz v w + dz (fun w => (Φ w : ℂ)) w * v w := rfl
  have hm : DifferentiableAt ℝ (fun w => dz (fun w => (Φ w : ℂ)) w * v w) z := hdΦd.mul hvd
  rw [e, dzbar_add hdvd hm, dzbar_neg, dzbar_mul hdΦd hvd, hcomm, hlam, dbarAdjoint]
  ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Coercive identity, complex form:
`⟨D v, D v⟩_Φ = ⟨∂̄v, ∂̄v⟩_Φ + ∫ (ΔΦ/4) v conj(v) e^{−Φ}`. -/
theorem integral_dbarAdjoint_mul_conj (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω) {v : ℂ → ℂ}
    (hv : ContDiffOn ℝ 2 v Ω) (hvc : HasCompactSupport v) (hvΩ : tsupport v ⊆ Ω) :
    ∫ z, dbarAdjoint Φ v z * conj (dbarAdjoint Φ v z) * (Real.exp (-Φ z) : ℂ) =
      (∫ z, dzbar v z * conj (dzbar v z) * (Real.exp (-Φ z) : ℂ)) +
        ∫ z, ((Δ Φ z / 4 : ℝ) : ℂ) * v z * conj (v z) * (Real.exp (-Φ z) : ℂ) := by
  have h11 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  have hv' : ContDiffOn ℝ (1 + 1) v Ω := h11 ▸ hv
  have hΦ' : ContDiffOn ℝ (1 + 1) Φ Ω := h11 ▸ hΦ
  have hΦ1 : ContDiffOn ℝ 1 Φ Ω := hΦ.of_le one_le_two
  have hv1 : ContDiffOn ℝ 1 v Ω := hv.of_le one_le_two
  have hD : ContDiffOn ℝ 1 (dbarAdjoint Φ v) Ω := ContDiffOn.dbarAdjoint hΩ hΦ' hv'
  have hw : ContDiffOn ℝ 1 (dzbar v) Ω := hv'.dzbar hΩ
  have hwc : HasCompactSupport (dzbar v) :=
    IsCompact.of_isClosed_subset hvc (isClosed_tsupport _) (tsupport_dzbar_subset v)
  have A := integral_dzbar_mul_conj_weight hΩ hΦ1 hD hv1 hvc hvΩ
  have C := integral_dzbar_mul_conj_weight hΩ hΦ1 hv1 hw hwc
    ((tsupport_dzbar_subset v).trans hvΩ)
  have hvz : ∀ z ∉ tsupport v, v z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hec : ContinuousOn (fun z => ((Real.exp (-Φ z) : ℝ) : ℂ)) Ω :=
    continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hΦ1.continuousOn.neg)
  have hvC : ContinuousOn (fun z => conj (v z)) Ω :=
    (continuous_conj.comp_continuousOn hv1.continuousOn)
  have hP : Integrable fun z =>
      dzbar (dbarAdjoint Φ v) z * conj (v z) * (Real.exp (-Φ z) : ℂ) :=
    integrable_of_continuousOn_of_eq_zero hvc hvΩ
      ((((ContDiffOn.dzbar (n := 0) (by simpa using hD) hΩ).continuousOn).mul hvC).mul
        hec) fun z hz => by simp [hvz z hz]
  have hQ : Integrable fun z =>
      dbarAdjoint Φ (dzbar v) z * conj (v z) * (Real.exp (-Φ z) : ℂ) :=
    integrable_of_continuousOn_of_eq_zero hvc hvΩ
      ((((ContDiffOn.dbarAdjoint (n := 0) hΩ (by simpa using hΦ1)
        (by simpa using hw)).continuousOn).mul hvC).mul hec)
      fun z hz => by simp [hvz z hz]
  have hPQR : ∀ z, dzbar (dbarAdjoint Φ v) z * conj (v z) * (Real.exp (-Φ z) : ℂ) =
      dbarAdjoint Φ (dzbar v) z * conj (v z) * (Real.exp (-Φ z) : ℂ) +
        ((Δ Φ z / 4 : ℝ) : ℂ) * v z * conj (v z) * (Real.exp (-Φ z) : ℂ) := by
    intro z
    by_cases hz : z ∈ tsupport v
    · rw [dzbar_dbarAdjoint hΩ (hvΩ hz) hΦ hv]; ring
    · simp [hvz z hz]
  have hR : Integrable fun z =>
      ((Δ Φ z / 4 : ℝ) : ℂ) * v z * conj (v z) * (Real.exp (-Φ z) : ℂ) :=
    (hP.sub hQ).congr (Eventually.of_forall fun z => by rw [Pi.sub_apply, hPQR z]; ring)
  have hQC : ∫ z, dbarAdjoint Φ (dzbar v) z * conj (v z) * (Real.exp (-Φ z) : ℂ) =
      ∫ z, dzbar v z * conj (dzbar v z) * (Real.exp (-Φ z) : ℂ) := by
    have := congrArg conj C
    rw [← integral_conj, ← integral_conj] at this
    simp only [map_mul, conj_conj, conj_ofReal] at this
    calc _ = ∫ z, conj (v z) * dbarAdjoint Φ (dzbar v) z * (Real.exp (-Φ z) : ℂ) := by
          congr 1; funext z; ring
      _ = _ := this.symm
      _ = _ := by congr 1; funext z; ring
  rw [← A, integral_congr_ae (Eventually.of_forall hPQR), integral_add hQ hR, hQC]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Coercive identity for the formal adjoint:
`‖D v‖²_Φ = ‖∂v/∂z̄‖²_Φ + ∫ (ΔΦ/4) |v|² e^{−Φ}` for `v` of class `C²` with compact support
in `Ω` and `Φ` of class `C²` on `Ω`. -/
theorem integral_norm_dbarAdjoint_sq (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ 2 Φ Ω) {v : ℂ → ℂ}
    (hv : ContDiffOn ℝ 2 v Ω) (hvc : HasCompactSupport v) (hvΩ : tsupport v ⊆ Ω) :
    ∫ z, ‖dbarAdjoint Φ v z‖ ^ 2 * Real.exp (-Φ z) =
      (∫ z, ‖dzbar v z‖ ^ 2 * Real.exp (-Φ z)) +
        ∫ z, Δ Φ z / 4 * ‖v z‖ ^ 2 * Real.exp (-Φ z) := by
  have h := integral_dbarAdjoint_mul_conj hΩ hΦ hv hvc hvΩ
  have e : ∀ (a : ℂ) (t : ℝ), ((‖a‖ ^ 2 * t : ℝ) : ℂ) = a * conj a * (t : ℂ) := fun a t => by
    rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
  apply ofReal_injective
  rw [ofReal_add, ← integral_complex_ofReal, ← integral_complex_ofReal,
    ← integral_complex_ofReal]
  simp only [e]
  rw [h]
  congr 2; funext z
  push_cast [mul_assoc]
  rw [← mul_assoc (v z), mul_conj, normSq_eq_norm_sq]; push_cast; ring

end Complex
