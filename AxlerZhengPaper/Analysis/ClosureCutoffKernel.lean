import AxlerZhengPaper.Analysis.ClosureCutoff

/-! # The kernel of the contractive cutoff
Tonelli with the Schur bound on mF gives absolute integrability for unit
L² inputs directly. No global Schur bound on the input kernel is used.
-/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap Function
open scoped ENNReal ComplexConjugate

namespace AxlerZhengPaper.Analysis

local instance : IsFiniteMeasure diskMeasure := diskMeasureFinite

/-- PAPER: Main Axler Zheng.tex:507-517. Integrand for ⟪g, Xf⟫. -/
def pairIntegrand (F : D → D → ℂ) (f g : DiskL2) (p : D × D) : ℂ :=
  F p.1 p.2 * f p.2 * conj (g p.1)

/-- PAPER: Main Axler Zheng.tex:507-517. Absolute integrability is retained
so that differences of represented operators can be taken. -/
def kernelForm (X : DiskL2 →L[ℂ] DiskL2) (F : D → D → ℂ) : Prop :=
  Measurable (uncurry F) ∧ ∀ f g : DiskL2, ‖f‖ = 1 → ‖g‖ = 1 →
    Integrable (pairIntegrand F f g) (diskMeasure.prod diskMeasure) ∧
    inner ℂ g (X f) = ∫ p, pairIntegrand F f g p ∂(diskMeasure.prod diskMeasure)

variable {X Y : DiskL2 →L[ℂ] DiskL2} {F G : D → D → ℂ} {a : ℝ}

/-- PAPER: Main Axler Zheng.tex:507-517. Measurability of the scalar pairing. -/
theorem pairIntegrand_aemeasurable (hm : Measurable (uncurry F)) (f g : DiskL2) :
    AEMeasurable (pairIntegrand F f g) (diskMeasure.prod diskMeasure) :=
  (hm.aemeasurable.mul (Lp.aestronglyMeasurable f).aemeasurable.comp_snd).mul
    (Complex.continuous_conj.measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable g).aemeasurable.comp_fst)

/-- PAPER: Main Axler Zheng.tex:507-517. Schur's bilinear estimate on the product. -/
theorem pairIntegrand_bound (hm : Measurable (uncurry F)) (hb : SchurBound F a)
    (f g : DiskL2) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    ∫⁻ p, ‖pairIntegrand F f g p‖ₑ ∂(diskMeasure.prod diskMeasure) ≤ ENNReal.ofReal a := by
  rw [lintegral_prod _ (pairIntegrand_aemeasurable hm f g).enorm]
  have hc (x : ℂ) : ‖conj x‖ₑ = ‖x‖ₑ := by rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
  simpa only [pairIntegrand, enorm_mul, hc] using
    schurBilinear hm hb.1 hb.2 f g hf hg

/-- PAPER: Main Axler Zheng.tex:507-517. Integrate the row formula. -/
theorem kernelForm_of_represents (hx : representsKernel X F) (hb : SchurBound F a) :
    kernelForm X F := by
  refine ⟨hx.1, fun f g hf hg => ?_⟩
  have hi : Integrable (pairIntegrand F f g) (diskMeasure.prod diskMeasure) :=
    ⟨(pairIntegrand_aemeasurable hx.1 f g).aestronglyMeasurable,
      (pairIntegrand_bound hx.1 hb f g hf hg).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rw [L2.inner_def, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hx.2 f] with z hz
  simp only [pairIntegrand, RCLike.inner_apply, hz.2, integral_mul_const]

/-- PAPER: Main Axler Zheng.tex:544-562. Subtract kernel pairings. -/
theorem kernelForm.sub (hx : kernelForm X F) (hy : kernelForm Y G) :
    kernelForm (X - Y) (fun z w => F z w - G z w) := by
  refine ⟨hx.1.sub hy.1, fun f g hf hg => ?_⟩
  obtain ⟨hi, he⟩ := hx.2 f g hf hg
  obtain ⟨hj, he'⟩ := hy.2 f g hf hg
  have eq : pairIntegrand (fun z w => F z w - G z w) f g =
      fun p => pairIntegrand F f g p - pairIntegrand G f g p := by
    funext p
    simp only [pairIntegrand, sub_mul]
  rw [eq, integral_sub hi hj, sub_apply, inner_sub_right, he, he']
  exact ⟨hi.sub hj, rfl⟩

/-- PAPER: Main Axler Zheng.tex:535-562. Schur's test in pairing form. -/
theorem kernelForm.norm_le (hx : kernelForm X F) (ha : 0 ≤ a) (hb : SchurBound F a) :
    ‖X‖ ≤ a := by
  apply opNorm_le_of_re_inner_le ha
  intro f g hf hg
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_inner_symm, (hx.2 f g hf hg).2]
  apply (ENNReal.ofReal_le_ofReal_iff ha).mp
  rw [ofReal_norm]
  exact (enorm_integral_le_lintegral_enorm _).trans (pairIntegrand_bound hx.1 hb f g hf hg)

/-- PAPER: Main Axler Zheng.tex:507-517. The kernel mF. -/
def windowKernel (ρ : D → ℝ) (R : ℝ) (F : D → D → ℂ) (z w : D) : ℂ :=
  (overlap ρ R z w : ℂ) * F z w

variable {ρ : D → ℝ} {R : ℝ}

/-- PAPER: Main Axler Zheng.tex:507-517. Joint measurability of the two windows. -/
theorem windowProduct_measurable (hl : L₀ ρ) (R : ℝ) :
    Measurable (fun p : (D × D) × ℂ =>
      diskWindow ρ R p.1.1 p.2 * diskWindow ρ R p.1.2 p.2) := by
  have aux (f : ℂ × D → ℝ) (hf : Measurable f) :
      Measurable (fun p : (D × D) × ℂ => f (p.2, p.1.1) * f (p.2, p.1.2)) :=
    (hf.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (hf.comp (measurable_snd.prodMk measurable_fst.snd))
  exact aux _ (measurable_diskWindow hl R)

/-- PAPER: Main Axler Zheng.tex:507-517. Joint measurability after localization. -/
theorem windowKernel_measurable (hl : L₀ ρ) (R : ℝ) (hm : Measurable (uncurry F)) :
    Measurable (uncurry (windowKernel ρ R F)) := by
  have h := windowProduct_measurable hl R
  exact (h.stronglyMeasurable.integral_prod_right' (ν := planeArea)).measurable.complex_ofReal.mul hm

set_option maxHeartbeats 600000 in
/-- PAPER: Main Axler Zheng.tex:507-517. Fubini gives the kernel mF.
Only mF needs a Schur bound. -/
theorem windowCutoff_kernel (hl : L₀ ρ) (hp : ∀ z, 0 < ρ z) (hR : 0 < R)
    {J : DiskL2 →ₗᵢ[ℂ] WindowL2} (hJ : ∀ f, ∀ᵐ x ∂planeArea, ∀ᵐ z ∂diskMeasure,
      J f x z = (diskWindow ρ R z x : ℂ) * f z)
    (hx : representsKernel X F) (hb : SchurBound (windowKernel ρ R F) a) :
    kernelForm (windowCutoff J X) (windowKernel ρ R F) := by
  have hm := windowKernel_measurable hl R hx.1
  refine ⟨hm, fun f g hf hg => ?_⟩
  let μ := diskMeasure.prod diskMeasure
  let B := pairIntegrand F f g
  let G := pairIntegrand (windowKernel ρ R F) f g
  let W := fun (p : D × D) (x : ℂ) => diskWindow ρ R p.1 x * diskWindow ρ R p.2 x
  let H := fun (p : D × D) (x : ℂ) => (W p x : ℂ) * B p
  have mw : Measurable (uncurry W) := windowProduct_measurable hl R
  have mh : AEMeasurable (uncurry H) (μ.prod planeArea) :=
    mw.complex_ofReal.aemeasurable.mul (pairIntegrand_aemeasurable hx.1 f g).comp_fst
  have eq (p : D × D) : G p = (overlap ρ R p.1 p.2 : ℂ) * B p := by
    simp only [G, B, pairIntegrand, windowKernel, mul_assoc]
  have he (p : D × D) : (∫⁻ x, ‖H p x‖ₑ ∂planeArea) = ‖G p‖ₑ := by
    have hn (x) : 0 ≤ W p x :=
      mul_nonneg (diskWindow_nonneg hp hR _ x) (diskWindow_nonneg hp hR _ x)
    simp_rw [H, enorm_mul, ← ofReal_norm (W p _ : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (hn _)]
    rw [lintegral_mul_const' _ _ (by finiteness), eq, enorm_mul,
      ← ofReal_norm (overlap ρ R p.1 p.2 : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (overlap_bounds hp hR _ _).1]
    exact congrArg (· * ‖B p‖ₑ) (window_mass hp hR _ _)
  have ht : (∫⁻ p, ‖G p‖ₑ ∂μ) < ⊤ :=
    (pairIntegrand_bound hm hb f g hf hg).trans_lt ENNReal.ofReal_lt_top
  have hi : Integrable (uncurry H) (μ.prod planeArea) := by
    refine ⟨mh.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ mh.enorm]
    change (∫⁻ p, ∫⁻ x, ‖H p x‖ₑ ∂planeArea ∂μ) < ⊤
    simp_rw [he]
    exact ht
  refine ⟨⟨(pairIntegrand_aemeasurable hm f g).aestronglyMeasurable, ht⟩, ?_⟩
  have eq' : (∫ p, G p ∂μ) = ∫ q, uncurry H q ∂(μ.prod planeArea) := by
    rw [integral_prod _ hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      simp only [uncurry, H, integral_mul_const, integral_complex_ofReal, eq]
      rfl
  change inner ℂ g (adjoint J.toContinuousLinearMap (X.compLpL 2 planeArea (J f))) =
    ∫ p, G p ∂μ
  rw [eq', integral_prod_symm _ hi, adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae, X.coeFn_compLpL (J f), hJ f, hJ g] with x ix ex fx gx
  change inner ℂ (J g x) _ = _
  rw [ex, L2.inner_def, integral_prod _ ix]
  apply integral_congr_ae
  filter_upwards [gx, hx.2 (J f x)] with z gz hz
  rw [RCLike.inner_apply, gz, hz.2, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [fx] with w fw
  simp only [fw, uncurry, H, B, W, pairIntegrand, Complex.ofReal_mul, map_mul,
    Complex.conj_ofReal]
  ring

#print axioms pairIntegrand_aemeasurable
#print axioms pairIntegrand_bound
#print axioms kernelForm_of_represents
#print axioms kernelForm.sub
#print axioms kernelForm.norm_le
#print axioms windowProduct_measurable
#print axioms windowKernel_measurable
#print axioms windowCutoff_kernel

end AxlerZhengPaper.Analysis
