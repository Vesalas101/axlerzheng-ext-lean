import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Wirtinger derivatives

For `f : ℂ → E` with `E` a complex normed space and `z = x + i y`,
`∂f/∂z = (∂f/∂x − i ∂f/∂y)/2` and `∂f/∂z̄ = (∂f/∂x + i ∂f/∂y)/2`, written here with the
real Fréchet derivative: `∂f/∂x = fderiv ℝ f z 1` and `∂f/∂y = fderiv ℝ f z I`.
Both are zero where `f` is not real differentiable, as `fderiv` is.

The file proves the product, conjugation and exponential rules, the holomorphic case,
and `∂²f/∂z̄∂z = ∂²f/∂z∂z̄ = Δf/4` for `C²` functions.
-/

open Complex ComplexConjugate InnerProductSpace Laplacian

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The Wirtinger derivative `∂f/∂z = (∂f/∂x − i ∂f/∂y)/2`. -/
noncomputable def dz (f : ℂ → E) (z : ℂ) : E :=
  (1 / 2 : ℂ) • (fderiv ℝ f z 1 - I • fderiv ℝ f z I)

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
The Wirtinger derivative `∂f/∂z̄ = (∂f/∂x + i ∂f/∂y)/2`. -/
noncomputable def dzbar (f : ℂ → E) (z : ℂ) : E :=
  (1 / 2 : ℂ) • (fderiv ℝ f z 1 + I • fderiv ℝ f z I)

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂f/∂z` from a given real derivative. -/
theorem dz_eq_of_hasFDerivAt {f : ℂ → E} {f' : ℂ →L[ℝ] E} {z : ℂ} (h : HasFDerivAt f f' z) :
    dz f z = (1 / 2 : ℂ) • (f' 1 - I • f' I) := by
  rw [dz, h.fderiv]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂f/∂z̄` from a given real derivative. -/
theorem dzbar_eq_of_hasFDerivAt {f : ℂ → E} {f' : ℂ →L[ℝ] E} {z : ℂ}
    (h : HasFDerivAt f f' z) : dzbar f z = (1 / 2 : ℂ) • (f' 1 + I • f' I) := by
  rw [dzbar, h.fderiv]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Holomorphic functions satisfy `∂f/∂z̄ = 0`. -/
theorem dzbar_eq_zero_of_differentiableAt {f : ℂ → E} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    dzbar f z = 0 := by
  rw [dzbar_eq_of_hasFDerivAt (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ)]
  simp [smul_smul]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
For holomorphic `f`, `∂f/∂z` is the complex derivative. -/
theorem dz_eq_deriv_of_differentiableAt {f : ℂ → E} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    dz f z = deriv f z := by
  rw [dz_eq_of_hasFDerivAt (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ)]
  simp
  rw [smul_smul, I_mul_I]
  module

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Additivity of `∂/∂z`. -/
theorem dz_add {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w => f w + g w) z = dz f z + dz g z := by
  rw [dz_eq_of_hasFDerivAt (hf.hasFDerivAt.fun_add hg.hasFDerivAt), dz, dz]
  simp only [add_apply]; module

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Additivity of `∂/∂z̄`. -/
theorem dzbar_add {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dzbar (fun w => f w + g w) z = dzbar f z + dzbar g z := by
  rw [dzbar_eq_of_hasFDerivAt (hf.hasFDerivAt.fun_add hg.hasFDerivAt), dzbar, dzbar]
  simp only [add_apply]; module

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂/∂z` commutes with negation. -/
theorem dz_neg (f : ℂ → E) (z : ℂ) : dz (fun w => -f w) z = -dz f z := by
  rw [dz, dz, fderiv_fun_neg]; simp only [neg_apply]; module

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂/∂z̄` commutes with negation. -/
theorem dzbar_neg (f : ℂ → E) (z : ℂ) : dzbar (fun w => -f w) z = -dzbar f z := by
  rw [dzbar, dzbar, fderiv_fun_neg]; simp only [neg_apply]; module

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Product rule for `∂/∂z`. -/
theorem dz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w => f w * g w) z = dz f z * g z + f z * dz g z := by
  rw [dz_eq_of_hasFDerivAt (hf.hasFDerivAt.fun_mul hg.hasFDerivAt), dz, dz]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Product rule for `∂/∂z̄`. -/
theorem dzbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dzbar (fun w => f w * g w) z = dzbar f z * g z + f z * dzbar g z := by
  rw [dzbar_eq_of_hasFDerivAt (hf.hasFDerivAt.fun_mul hg.hasFDerivAt), dzbar, dzbar]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂(conj f)/∂z̄ = conj(∂f/∂z)`. -/
theorem dzbar_conj (f : ℂ → ℂ) (z : ℂ) : dzbar (fun w => conj (f w)) z = conj (dz f z) := by
  have : (fun w => conj (f w)) = conjCLE ∘ f := rfl
  rw [dzbar, dz, this, conjCLE.comp_fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    conjCLE_apply, smul_eq_mul, map_mul, map_sub, conj_I, map_div₀, map_one, map_ofNat]
  ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂(conj f)/∂z = conj(∂f/∂z̄)`. -/
theorem dz_conj (f : ℂ → ℂ) (z : ℂ) : dz (fun w => conj (f w)) z = conj (dzbar f z) := by
  have : (fun w => conj (f w)) = conjCLE ∘ f := rfl
  rw [dzbar, dz, this, conjCLE.comp_fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    conjCLE_apply, smul_eq_mul, map_mul, map_add, conj_I, map_div₀, map_one, map_ofNat]
  ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
For real `Φ`, `∂Φ/∂z̄ = conj(∂Φ/∂z)`. -/
theorem dzbar_ofReal (Φ : ℂ → ℝ) (z : ℂ) :
    dzbar (fun w => (Φ w : ℂ)) z = conj (dz (fun w => (Φ w : ℂ)) z) := by
  rw [← dzbar_conj]; simp only [conj_ofReal]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Chain rule for `exp ∘ f` and `∂/∂z`. -/
theorem dz_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun w => exp (f w)) z = exp (f z) * dz f z := by
  rw [dz_eq_of_hasFDerivAt hf.hasFDerivAt.cexp, dz]
  simp only [smul_apply, smul_eq_mul]; ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Chain rule for `exp ∘ f` and `∂/∂z̄`. -/
theorem dzbar_cexp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dzbar (fun w => exp (f w)) z = exp (f z) * dzbar f z := by
  rw [dzbar_eq_of_hasFDerivAt hf.hasFDerivAt.cexp, dzbar]
  simp only [smul_apply, smul_eq_mul]; ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Real derivative of `∂f/∂z` in terms of the second derivative of `f`. -/
theorem hasFDerivAt_dz {f : ℂ → E} {z : ℂ} (h : DifferentiableAt ℝ (fderiv ℝ f) z) :
    HasFDerivAt (dz f) ((1 / 2 : ℂ) • ((fderiv ℝ (fderiv ℝ f) z).flip 1 -
      I • (fderiv ℝ (fderiv ℝ f) z).flip I)) z := by
  have h1 := h.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)
  have hI := h.hasFDerivAt.clm_apply (hasFDerivAt_const I z)
  simp only [ContinuousLinearMap.comp_zero, zero_add] at h1 hI
  exact (h1.sub (hI.const_smul I)).const_smul (1 / 2 : ℂ)

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Real derivative of `∂f/∂z̄` in terms of the second derivative of `f`. -/
theorem hasFDerivAt_dzbar {f : ℂ → E} {z : ℂ} (h : DifferentiableAt ℝ (fderiv ℝ f) z) :
    HasFDerivAt (dzbar f) ((1 / 2 : ℂ) • ((fderiv ℝ (fderiv ℝ f) z).flip 1 +
      I • (fderiv ℝ (fderiv ℝ f) z).flip I)) z := by
  have h1 := h.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)
  have hI := h.hasFDerivAt.clm_apply (hasFDerivAt_const I z)
  simp only [ContinuousLinearMap.comp_zero, zero_add] at h1 hI
  exact (h1.add (hI.const_smul I)).const_smul (1 / 2 : ℂ)

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
A `C²` function has a differentiable derivative. -/
theorem ContDiffAt.differentiableAt_fderiv {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fderiv ℝ f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂²f/∂z̄∂z = (f_xx + f_yy)/4` for `C²` functions (symmetry of second derivatives). -/
theorem dzbar_dz {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dzbar (dz f) z = (1 / 4 : ℂ) • (fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I) := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [dzbar_eq_of_hasFDerivAt (hasFDerivAt_dz hf.differentiableAt_fderiv)]
  simp only [smul_apply, sub_apply,
    ContinuousLinearMap.flip_apply]
  rw [hs I 1]
  simp only [smul_sub, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂²f/∂z∂z̄ = (f_xx + f_yy)/4` for `C²` functions. -/
theorem dz_dzbar {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dzbar f) z = (1 / 4 : ℂ) • (fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I) := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [dz_eq_of_hasFDerivAt (hasFDerivAt_dzbar hf.differentiableAt_fderiv)]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.flip_apply]
  rw [hs I 1]
  simp only [smul_sub, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> simp [I_sq] <;> ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂²f/∂z̄∂z = Δf/4` with Mathlib's Laplacian. -/
theorem dzbar_dz_eq_laplacian {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dzbar (dz f) z = (1 / 4 : ℂ) • Δ f z := by
  rw [dzbar_dz hf, laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂²f/∂z∂z̄ = Δf/4` with Mathlib's Laplacian. -/
theorem dz_dzbar_eq_laplacian {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    dz (dzbar f) z = (1 / 4 : ℂ) • Δ f z := by
  rw [dz_dzbar hf, ← dzbar_dz hf, dzbar_dz_eq_laplacian hf]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
For real `C²` `Φ`, `Φ_zz̄ = ΔΦ/4` is real. -/
theorem dzbar_dz_ofReal {Φ : ℂ → ℝ} {z : ℂ} (hΦ : ContDiffAt ℝ 2 Φ z) :
    dzbar (dz (fun w => (Φ w : ℂ))) z = ((Δ Φ z / 4 : ℝ) : ℂ) := by
  have h : ContDiffAt ℝ 2 (fun w => (Φ w : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hΦ
  rw [dzbar_dz_eq_laplacian h]
  have : (fun w => (Φ w : ℂ)) = ofRealCLM ∘ Φ := rfl
  rw [this, hΦ.laplacian_CLM_comp_left]
  simp [smul_eq_mul, ofRealCLM_apply]; ring

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂f/∂z` loses one derivative. -/
theorem _root_.ContDiffOn.dz {f : ℂ → E} {Ω : Set ℂ} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ (n + 1) f Ω) (hΩ : IsOpen Ω) : ContDiffOn ℝ n (dz f) Ω := by
  have h := hf.fderiv_of_isOpen hΩ le_rfl
  exact ((h.clm_apply contDiffOn_const).sub
    ((h.clm_apply contDiffOn_const).const_smul I)).const_smul (1 / 2 : ℂ)

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
`∂f/∂z̄` loses one derivative. -/
theorem _root_.ContDiffOn.dzbar {f : ℂ → E} {Ω : Set ℂ} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ (n + 1) f Ω) (hΩ : IsOpen Ω) : ContDiffOn ℝ n (dzbar f) Ω := by
  have h := hf.fderiv_of_isOpen hΩ le_rfl
  exact ((h.clm_apply contDiffOn_const).add
    ((h.clm_apply contDiffOn_const).const_smul I)).const_smul (1 / 2 : ℂ)

end Complex
