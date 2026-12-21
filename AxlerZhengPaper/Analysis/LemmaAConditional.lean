import AxlerZhengPaper.Analysis.LemmaAScale
import AxlerZhengPaper.Analysis.HarmonicNormalization
import AxlerZhengPaper.Analysis.BergmanKernelContinuity
import AxlerZhengPaper.Analysis.BergmanPointwiseBound
import AxlerZhengPaper.Analysis.KernelEstimates
import AxlerZhengPaper.Analysis.Osgood
import AxlerZhengPaper.Analysis.ConjDiagonalUniqueness
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Lemma A under the diagonal estimate (6)

The rescaled normalized kernels `q_a(u) = ρ(a) e^{-conj h_a(p_a u)} K_{p_a u}` with
`p_a(u) = a + ρ(a) u` (Main Axler Zheng.tex:130-222). Here `h_a` is a holomorphic function
on `ball a (ρ(a) L)` from the harmonic normalization, applied in the original coordinates,
so `h_a(p_a u)` is the manuscript's `h_a(u)`.
-/

noncomputable section
open Metric Filter Topology ComplexConjugate
open scoped Classical

namespace AxlerZhengPaper.Analysis

/-- INTERNAL: Points of `ℂ` as points of the disk (junk value `0` outside). -/
def toD (z : ℂ) : D := if h : z ∈ D then ⟨z, h⟩ else ⟨0, by simp [D]⟩

theorem toD_val {z : ℂ} (h : z ∈ D) : (toD z).val = z := by simp [toD, h]

theorem toD_coe (z : D) : toD z.val = z := Subtype.ext (toD_val z.2)

theorem continuousAt_toD {z : ℂ} (h : z ∈ D) : ContinuousAt toD z := by
  rw [ContinuousAt, tendsto_subtype_rng, toD_val h]
  refine tendsto_id.congr' ?_
  filter_upwards [(isOpen_ball : IsOpen D).mem_nhds h] with y hy using (toD_val hy).symm

/-- INTERNAL: `K_z = ‖K_z‖ k_z`, also when `K_z = 0`. -/
theorem K_eq_smul_k {Q : ℂ → ℝ} (z : D) : K Q z = ‖K Q z‖ • k Q z := by
  unfold k
  rw [smul_smul]
  rcases eq_or_ne ‖K Q z‖ 0 with h | h
  · rw [h, zero_mul, zero_smul]; exact norm_eq_zero.mp h
  · rw [mul_inv_cancel₀ h, one_smul]

theorem inner_smul_left_H {Q : ℂ → ℝ} (x y : H Q) (μ : ℂ) :
    inner ℂ (μ • x) y = conj μ * inner ℂ x y := inner_smul_left x y μ

theorem inner_smul_right_H {Q : ℂ → ℝ} (x y : H Q) (μ : ℂ) :
    inner ℂ x (μ • y) = μ * inner ℂ x y := inner_smul_right x y μ

theorem norm_inner_smul_smul {Q : ℂ → ℝ} (S : H Q →L[ℂ] H Q) (x y : H Q) (μ ν : ℂ) :
    ‖inner ℂ (μ • x) (S (ν • y))‖ = ‖μ‖ * ‖ν‖ * ‖inner ℂ x (S y)‖ := by
  rw [map_smul, inner_smul_left_H, inner_smul_right_H, norm_mul, norm_mul, Complex.norm_conj,
    mul_assoc]

/-- The rescaling `p_a(u) = a + ρ(a) u`. PAPER: Main Axler Zheng.tex:72,140 -/
def pt (ρ : D → ℝ) (a : D) (u : ℂ) : ℂ := a.val + (ρ a : ℂ) * u

/-- The coefficient `ρ(a) e^{-conj h_a(u)}`. PAPER: Main Axler Zheng.tex:163-166 -/
def qcoef (ρ : D → ℝ) (h : D → ℂ → ℂ) (a : D) (u : ℂ) : ℂ :=
  (ρ a : ℂ) * Complex.exp (-(conj (h a (pt ρ a u))))

/-- `q_a(u) = ρ(a) e^{-conj h_a(u)} K_{p_a(u)}`. PAPER: Main Axler Zheng.tex:163-166 -/
def qvec (Q : ℂ → ℝ) (ρ : D → ℝ) (h : D → ℂ → ℂ) (a : D) (u : ℂ) : H Q :=
  qcoef ρ h a u • K Q (toD (pt ρ a u))

/-- `F_a(u, v) = ⟨S q_a(v), q_a(u)⟩`. PAPER: Main Axler Zheng.tex:176-182 (eq:F) -/
def Fker (Q : ℂ → ℝ) (ρ : D → ℝ) (h : D → ℂ → ℂ) (S : H Q →L[ℂ] H Q) (a : D)
    (u v : ℂ) : ℂ :=
  inner ℂ (qvec Q ρ h a u) (S (qvec Q ρ h a v))

/-- `G_a(u, v) = F_a(u, conj v)`. PAPER: Main Axler Zheng.tex:188 -/
def Gker (Q : ℂ → ℝ) (ρ : D → ℝ) (h : D → ℂ → ℂ) (S : H Q →L[ℂ] H Q) (a : D)
    (p : ℂ × ℂ) : ℂ :=
  Fker Q ρ h S a p.1 (conj p.2)

section

variable {Q : ℂ → ℝ} {ρ : D → ℝ} {h : D → ℂ → ℂ} {S : H Q →L[ℂ] H Q}

theorem qvec_def (a : D) (u : ℂ) :
    qvec Q ρ h a u = qcoef ρ h a u • K Q (toD (pt ρ a u)) := rfl

theorem qvec_eq_smul_k (a : D) (u : ℂ) :
    qvec Q ρ h a u = (qcoef ρ h a u * (‖K Q (toD (pt ρ a u))‖ : ℂ)) • k Q (toD (pt ρ a u)) := by
  rw [qvec, mul_smul, Complex.coe_smul]
  exact congrArg _ (K_eq_smul_k _)

theorem norm_qcoef {a : D} (hρa : 0 ≤ ρ a) (u : ℂ) :
    ‖qcoef ρ h a u‖ = ρ a * Real.exp (-(h a (pt ρ a u)).re) := by
  rw [qcoef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρa,
    Complex.norm_exp, Complex.neg_re, Complex.conj_re]

theorem norm_qvec {a : D} (hρa : 0 ≤ ρ a) (u : ℂ) :
    ‖qvec Q ρ h a u‖ = ρ a * Real.exp (-(h a (pt ρ a u)).re) * ‖K Q (toD (pt ρ a u))‖ := by
  rw [qvec, norm_smul, norm_qcoef hρa]

/-- PAPER: Main Axler Zheng.tex:212-218
`|F_a(u, v)| = |c_u| ‖K_{p_a u}‖ |c_v| ‖K_{p_a v}‖ |⟨S k_{p_a v}, k_{p_a u}⟩|`. -/
theorem norm_Fker (a : D) (u v : ℂ) :
    ‖Fker Q ρ h S a u v‖ = (‖qcoef ρ h a u‖ * ‖K Q (toD (pt ρ a u))‖) *
      (‖qcoef ρ h a v‖ * ‖K Q (toD (pt ρ a v))‖) *
      ‖inner ℂ (k Q (toD (pt ρ a u))) (S (k Q (toD (pt ρ a v))))‖ := by
  rw [Fker, qvec_eq_smul_k, qvec_eq_smul_k (u := v), norm_inner_smul_smul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, norm_norm, norm_norm]

end

theorem adjoint_inner_H {Q : ℂ → ℝ} [CompleteSpace (H Q)] (S : H Q →L[ℂ] H Q) (x y : H Q) :
    inner ℂ (S.adjoint y) x = inner ℂ y (S x) := ContinuousLinearMap.adjoint_inner_left S x y

theorem inner_conj_symm_H {Q : ℂ → ℝ} (x y : H Q) :
    conj (inner ℂ y x) = inner ℂ x y := inner_conj_symm x y

/-- INTERNAL: The reproducing property with holomorphic representatives. -/
def Reproducing (Q : ℂ → ℝ) : Prop :=
  ∀ (f : H Q) (g : ℂ → ℂ), DifferentiableOn ℂ g D →
    ⇑f.val =ᵐ[WeightedArea Q] g → ∀ z : D, inner ℂ (K Q z) f = g z.val

section Holomorphy

variable {Q : ℂ → ℝ} {ρ : D → ℝ} {h : D → ℂ → ℂ} {S : H Q →L[ℂ] H Q}

theorem exists_rep (hrep : Reproducing Q) (f : H Q) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ ∀ z ∈ D, inner ℂ (K Q (toD z)) f = g z := by
  obtain ⟨g, hg, he⟩ := f.property
  exact ⟨g, hg, fun z hz => by rw [hrep f g hg he (toD z), toD_val hz]⟩

theorem pt_mem_ball {a : D} (hρa : 0 < ρ a) {L : ℝ} {u : ℂ} (hu : u ∈ ball (0 : ℂ) L) :
    pt ρ a u ∈ ball a.val (ρ a * L) := by
  rw [mem_ball, dist_eq_norm, pt, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hρa]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) hρa

theorem differentiable_pt (a : D) : Differentiable ℂ (pt ρ a) := by
  unfold pt; fun_prop

theorem conj_qcoef (a : D) (u : ℂ) :
    conj (qcoef ρ h a u) = (ρ a : ℂ) * Complex.exp (-(h a (pt ρ a u))) := by
  rw [qcoef, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_conj]

theorem conj_mem_ball {L : ℝ} {v : ℂ} (hv : v ∈ ball (0 : ℂ) L) : conj v ∈ ball (0 : ℂ) L := by
  rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.mp hv

/-- INTERNAL: `ρ(a) e^{-h_a} g ∘ p_a` is holomorphic on the rescaled disk. -/
theorem differentiableAt_slice {a : D} {L : ℝ} (hρa : 0 < ρ a)
    (hball : ball a.val (ρ a * L) ⊆ D) (hh : DifferentiableOn ℂ (h a) (ball a.val (ρ a * L)))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) {u : ℂ} (hu : u ∈ ball (0 : ℂ) L) :
    DifferentiableAt ℂ (fun u => (ρ a : ℂ) * Complex.exp (-(h a (pt ρ a u))) * g (pt ρ a u)) u := by
  have hp : DifferentiableAt ℂ (pt ρ a) u := differentiable_pt a u
  have h1 : DifferentiableAt ℂ (fun u => h a (pt ρ a u)) u :=
    (hh.differentiableAt (isOpen_ball.mem_nhds (pt_mem_ball hρa hu))).comp u hp
  have h2 : DifferentiableAt ℂ (fun u => g (pt ρ a u)) u :=
    (hg.differentiableAt ((isOpen_ball : IsOpen D).mem_nhds (hball (pt_mem_ball hρa hu)))).comp u hp
  exact ((differentiableAt_const _).mul h1.neg.cexp).mul h2

/-- PAPER: Main Axler Zheng.tex:163-166
`u ↦ q_a(u)` is norm continuous on the rescaled disk. -/
theorem continuousOn_qvec (hKc : Continuous (K Q)) {a : D} {L : ℝ} (hρa : 0 < ρ a)
    (hball : ball a.val (ρ a * L) ⊆ D) (hh : DifferentiableOn ℂ (h a) (ball a.val (ρ a * L))) :
    ContinuousOn (qvec Q ρ h a) (ball 0 L) := by
  intro u hu
  have h1 : ContinuousAt (fun u => h a (pt ρ a u)) u :=
    ((hh.differentiableAt (isOpen_ball.mem_nhds (pt_mem_ball hρa hu))).continuousAt).comp
      (differentiable_pt a u).continuousAt
  have h2 : ContinuousAt (fun u => K Q (toD (pt ρ a u))) u :=
    hKc.continuousAt.comp ((continuousAt_toD (hball (pt_mem_ball hρa hu))).comp
      (differentiable_pt a u).continuousAt)
  have h3 : ContinuousAt (qcoef ρ h a) u :=
    continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
      (Complex.continuous_conj.continuousAt.comp h1).neg)
  exact (h3.smul h2).continuousWithinAt

/-- PAPER: Main Axler Zheng.tex:183-188
`G_a(u, v) = F_a(u, conj v)` is jointly holomorphic on the bidisk `Ω_L`: holomorphic slices
come from reproduction, the adjoint and conjugation, joint continuity from the norm
continuity of `q_a`, and Osgood's lemma combines them. -/
theorem Gker_differentiableOn [CompleteSpace (H Q)] (hrep : Reproducing Q)
    (hKc : Continuous (K Q)) {a : D} {L : ℝ} (hρa : 0 < ρ a)
    (hball : ball a.val (ρ a * L) ⊆ D) (hh : DifferentiableOn ℂ (h a) (ball a.val (ρ a * L))) :
    DifferentiableOn ℂ (Gker Q ρ h S a) (ball 0 L ×ˢ ball 0 L) := by
  have hqc := continuousOn_qvec hKc hρa hball hh
  have hD : ∀ u ∈ ball (0 : ℂ) L, pt ρ a u ∈ D := fun u hu => hball (pt_mem_ball hρa hu)
  have hGc : ContinuousOn (Gker Q ρ h S a) (ball 0 L ×ˢ ball 0 L) := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ => qvec Q ρ h a p.1) (ball 0 L ×ˢ ball 0 L) :=
      hqc.comp continuousOn_fst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : ℂ × ℂ => S (qvec Q ρ h a (conj p.2)))
        (ball 0 L ×ˢ ball 0 L) :=
      S.continuous.comp_continuousOn (hqc.comp (Complex.continuous_conj.comp
        continuous_snd).continuousOn fun p hp => conj_mem_ball hp.2)
    exact h1.inner h2
  refine Complex.osgood_prod (isOpen_ball.prod isOpen_ball) hGc ?_ ?_
  · intro w z hz
    obtain ⟨hz1, -⟩ := hz
    obtain ⟨g, hg, hgr⟩ := exists_rep hrep (S (qvec Q ρ h a (conj w)))
    have heq : (fun u => Gker Q ρ h S a (u, w)) =ᶠ[𝓝 z]
        fun u => (ρ a : ℂ) * Complex.exp (-(h a (pt ρ a u))) * g (pt ρ a u) := by
      filter_upwards [isOpen_ball.mem_nhds hz1] with u hu
      simp only [Gker, Fker]
      rw [qvec_def a u, inner_smul_left_H, conj_qcoef, hgr _ (hD u hu)]
    exact ((differentiableAt_slice hρa hball hh hg hz1).congr_of_eventuallyEq
      heq).differentiableWithinAt
  · intro z w hw
    obtain ⟨-, hw1⟩ := hw
    obtain ⟨g, hg, hgr⟩ := exists_rep hrep (S.adjoint (qvec Q ρ h a z))
    set ψ : ℂ → ℂ := fun v => (ρ a : ℂ) * Complex.exp (-(h a (pt ρ a v))) * g (pt ρ a v)
      with hψ
    have heq : (fun v => Gker Q ρ h S a (z, v)) =ᶠ[𝓝 w] (conj ∘ ψ ∘ conj) := by
      filter_upwards [isOpen_ball.mem_nhds hw1] with v hv
      have hcv := conj_mem_ball hv
      simp only [Gker, Fker, Function.comp, hψ]
      rw [qvec_def a (conj v), map_smul, inner_smul_right_H, ← adjoint_inner_H, ← inner_conj_symm_H,
        hgr _ (hD _ hcv), ← conj_qcoef, map_mul, Complex.conj_conj]
    have hψd : DifferentiableAt ℂ ψ (conj w) :=
      differentiableAt_slice hρa hball hh hg (conj_mem_ball hw1)
    have : DifferentiableAt ℂ (conj ∘ ψ ∘ conj) w := by
      rw [differentiableAt_conj_conj_iff]; exact hψd
    exact (this.congr_of_eventuallyEq heq).differentiableWithinAt

/-- PAPER: Main Axler Zheng.tex:189-192
Cauchy–Schwarz bound `|G_a| ≤ M² ‖S‖` on `Ω_L`. -/
theorem norm_Gker_le {a : D} {L M : ℝ}
    (hq : ∀ u ∈ ball (0 : ℂ) L, ‖qvec Q ρ h a u‖ ≤ M) :
    ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) L, ‖Gker Q ρ h S a p‖ ≤ M * M * ‖S‖ := by
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hq u hu)
  simp only [Gker, Fker]
  calc ‖inner ℂ (qvec Q ρ h a u) (S (qvec Q ρ h a (conj v)))‖
      ≤ ‖qvec Q ρ h a u‖ * ‖S (qvec Q ρ h a (conj v))‖ := norm_inner_le_norm _ _
    _ ≤ ‖qvec Q ρ h a u‖ * (‖S‖ * ‖qvec Q ρ h a (conj v)‖) := by
        gcongr; exact S.le_opNorm _
    _ ≤ M * (‖S‖ * M) := by
        gcongr
        · exact hq u hu
        · exact hq _ (conj_mem_ball hv)
    _ = M * M * ‖S‖ := by ring

end Holomorphy

/-- INTERNAL: real inequalities behind eq:normalization. -/
theorem qnorm_bounds_aux {ρa ρz Kn Qz Rh c₁ C₁ N : ℝ} (hρa : 0 < ρa) (hρz1 : ρa / 2 ≤ ρz)
    (hρz2 : ρz ≤ 2 * ρa) (hlow : c₁ / ρz ≤ Real.exp (-Qz) * Kn)
    (hup : Real.exp (-Qz) * Kn ≤ C₁ / ρz) (hN1 : -N ≤ Qz - Rh) (hN2 : Qz - Rh ≤ 0)
    (hc₁ : 0 < c₁) :
    c₁ * Real.exp (-N) / 2 ≤ ρa * Real.exp (-Rh) * Kn ∧
      ρa * Real.exp (-Rh) * Kn ≤ 2 * C₁ := by
  have hρz : 0 < ρz := by linarith
  have key : ρa * Real.exp (-Rh) * Kn = ρa * Real.exp (Qz - Rh) * (Real.exp (-Qz) * Kn) := by
    rw [show -Rh = (Qz - Rh) + -Qz by ring, Real.exp_add]; ring
  have hX : 0 ≤ Real.exp (-Qz) * Kn := (div_pos hc₁ hρz).le.trans hlow
  rw [key]
  constructor
  · calc c₁ * Real.exp (-N) / 2 = ρa * Real.exp (-N) * (c₁ / (2 * ρa)) := by
          field_simp
      _ ≤ ρa * Real.exp (Qz - Rh) * (c₁ / ρz) := by
          gcongr
      _ ≤ ρa * Real.exp (Qz - Rh) * (Real.exp (-Qz) * Kn) := by gcongr
  · calc ρa * Real.exp (Qz - Rh) * (Real.exp (-Qz) * Kn) ≤ ρa * 1 * (C₁ / ρz) := by
          gcongr
          · exact Real.exp_le_one_iff.mpr hN2
      _ ≤ ρa * 1 * (C₁ / (ρa / 2)) := by
          have hC₁ : 0 ≤ C₁ := by
            have := hX.trans hup
            exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hρz)
          gcongr
      _ = 2 * C₁ := by field_simp

/-- INTERNAL: (5) gives `ΔQ ≤ 1 / (c ρ)²`. TEXLINE: Main Axler Zheng.tex:54-56,142-145 -/
theorem laplacian_le_of_scale {Q : ℂ → ℝ} {ρ : D → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (z : D)
    (hΔ : 0 < Laplacian.laplacian Q z.val) (hρz : 0 < ρ z)
    (hsc : c₀ * ρ z ≤ 1 / Real.sqrt (Laplacian.laplacian Q z.val)) :
    Laplacian.laplacian Q z.val ≤ 1 / (c₀ ^ 2 * ρ z ^ 2) := by
  set Δ := Laplacian.laplacian Q z.val
  have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have h1 : c₀ * ρ z * Real.sqrt Δ ≤ 1 := by rwa [le_div_iff₀ hs] at hsc
  have h2 : (c₀ * ρ z * Real.sqrt Δ) ^ 2 ≤ 1 := by
    have : 0 ≤ c₀ * ρ z * Real.sqrt Δ := by positivity
    nlinarith
  rw [mul_pow, Real.sq_sqrt hΔ.le] at h2
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- PAPER: Main Axler Zheng.tex:130-222 (Lemma A)
Lemma A for every bounded `S`, under the diagonal estimate (6). -/
theorem localPairDecayOfDiagonal {Q : ℂ → ℝ} (hQ : W₀ Q) {ρ : D → ℝ} (hρ : ScaleFor Q ρ)
    (hdiag : DiagonalEstimate Q ρ)
    (S : H Q →L[ℂ] H Q) (hS : BoundaryZero (Berezin Q S)) : localPairDecay Q ρ S := by
  intro R hR δ hδ
  -- the Bergman space facts
  obtain ⟨Cb, -, hb⟩ := bergmanPointwiseBound hQ ρ hρ
  have hc : Continuous (fun z : D => Cb / ρ z / Real.exp (-Q z.val)) :=
    (continuous_const.div (scaleContinuous hρ.2.1) (fun z => (hρ.1 z).ne')).div
      (Real.continuous_exp.comp hQ.1.continuousOn.domRestrict.neg)
      (fun z => (Real.exp_pos _).ne')
  have : CompleteSpace (H Q) := bergmanCompleteOfLocalBound hb hc
  have hrep : Reproducing Q := bergmanKernelSpec hb hc
  have hKc := bergmanKernelContinuous hb hc
  obtain ⟨⟨c₁, hc₁, hlow⟩, C₁, hC₁, hup⟩ := hdiag
  obtain ⟨hpos, hl, c₀, C₀, hc₀, -, hsc⟩ := hρ
  -- fixed radii `R < L`
  set L := R + 1 with hLdef
  have hL : 0 < L := by linarith
  have hRL : R < L := by linarith
  obtain ⟨t₀, -, ht₀1, ht₀⟩ := scale_local hl (L := L) (ε := 1 / (2 * L)) (s := 0) hL
    (by positivity) (by norm_num)
  obtain ⟨t₁, -, ht₁1, ht₁⟩ := scale_le_mul_one_sub hl (ε := 1 / (2 * L)) (by positivity)
  set T := max t₀ t₁ with hT
  have hT1 : T < 1 := max_lt ht₀1 ht₁1
  have hball : ∀ a : D, T < ‖a.val‖ → closedBall a.val (ρ a * L) ⊆ D :=
    fun a ha => (ht₀ a ((le_max_left _ _).trans_lt ha)).1
  have hratio : ∀ a : D, T < ‖a.val‖ → ∀ z : D, ‖z.val - a.val‖ ≤ ρ a * L →
      ρ a / 2 ≤ ρ z ∧ ρ z ≤ 2 * ρ a := by
    intro a ha z hz
    have := (ht₀ a ((le_max_left _ _).trans_lt ha)).2.2 z hz
    rw [show 1 / (2 * L) * L * ρ a = ρ a / 2 by field_simp] at this
    have hρa := hpos a
    constructor <;> linarith [(abs_le.mp this).1, (abs_le.mp this).2]
  have hesc : ∀ a : D, T < ‖a.val‖ → ∀ z ∈ closedBall a.val (ρ a * L),
      (3 * ‖a.val‖ - 1) / 2 ≤ ‖z‖ := by
    intro a ha z hz
    have h1 := ht₁ a ((le_max_right _ _).trans_lt ha)
    have h2 : ρ a * L ≤ (1 - ‖a.val‖) / 2 := by
      calc ρ a * L ≤ 1 / (2 * L) * (1 - ‖a.val‖) * L := by gcongr
        _ = (1 - ‖a.val‖) / 2 := by field_simp
    have h3 := mem_closedBall_iff_norm.mp hz
    have h4 := norm_sub_norm_le a.val z
    rw [norm_sub_rev] at h4
    linarith
  -- harmonic normalization on `ball a (ρ(a) L)` (eq:harmonic)
  set N := L ^ 2 / c₀ ^ 2 with hN
  have hnorm : ∀ a : D, ∃ g : ℂ → ℂ, T < ‖a.val‖ →
      DifferentiableOn ℂ g (ball a.val (ρ a * L)) ∧ ∀ z ∈ ball a.val (ρ a * L),
        -N ≤ Q z - (g z).re ∧ Q z - (g z).re ≤ 0 := by
    intro a
    by_cases ha : T < ‖a.val‖
    swap
    · exact ⟨0, fun h' => absurd h' ha⟩
    have hρa := hpos a
    have hB := hball a ha
    set Cℓ := 4 / (c₀ ^ 2 * ρ a ^ 2) with hCℓ
    have hΔC : ∀ x ∈ ball a.val (ρ a * L), Laplacian.laplacian Q x ≤ Cℓ := by
      intro x hx
      have hxD : x ∈ D := hB (ball_subset_closedBall hx)
      have hz := toD_val hxD
      have hr := (hratio a ha (toD x) (by rw [hz]; exact (mem_ball_iff_norm.mp hx).le)).1
      have hρz := hpos (toD x)
      have := laplacian_le_of_scale hc₀ (toD x) (by rw [hz]; exact hQ.2.1 x hxD) hρz
        (hsc (toD x)).1
      rw [hz] at this
      refine this.trans ?_
      rw [hCℓ, div_le_div_iff₀ (by positivity) (by positivity)]
      have : ρ a ^ 2 ≤ 4 * ρ (toD x) ^ 2 := by nlinarith
      nlinarith [sq_nonneg c₀, mul_pos (pow_pos hc₀ 2) (pow_pos hρa 2)]
    obtain ⟨g, hg, hgb⟩ := exists_harmonic_normalization (u := Q) (C := Cℓ)
      (by positivity : 0 < ρ a * L) (hQ.1.continuousOn.mono hB)
      (hQ.1.mono (ball_subset_closedBall.trans hB))
      (fun x hx => (hQ.2.1 x (hB (ball_subset_closedBall hx))).le) hΔC
    refine ⟨g, fun _ => ⟨hg, fun z hz => ⟨?_, (hgb z hz).2⟩⟩⟩
    refine le_trans ?_ (hgb z hz).1
    have : Cℓ / 4 * (ρ a * L) ^ 2 = N := by rw [hCℓ, hN]; field_simp
    have h0 : 0 ≤ Cℓ / 4 * ‖z - a.val‖ ^ 2 := by positivity
    nlinarith
  choose h hh using hnorm
  -- normalization bounds (eq:normalization)
  set m := c₁ * Real.exp (-N) / 2 with hm
  set Mq := 2 * C₁ with hMq
  have hm0 : 0 < m := by positivity
  have hqb : ∀ a : D, T < ‖a.val‖ → ∀ u ∈ ball (0 : ℂ) L,
      m ≤ ‖qcoef ρ h a u‖ * ‖K Q (toD (pt ρ a u))‖ ∧
        ‖qcoef ρ h a u‖ * ‖K Q (toD (pt ρ a u))‖ ≤ Mq := by
    intro a ha u hu
    have hρa := hpos a
    have hp := pt_mem_ball hρa hu
    have hpD : pt ρ a u ∈ D := hball a ha (ball_subset_closedBall hp)
    have hz := toD_val hpD
    have hr := hratio a ha (toD (pt ρ a u)) (by rw [hz]; exact (mem_ball_iff_norm.mp hp).le)
    have hN' := (hh a ha).2 _ hp
    rw [norm_qcoef hρa.le]
    have hl' := hlow (toD (pt ρ a u))
    have hu' := hup (toD (pt ρ a u))
    rw [hz] at hl' hu'
    exact qnorm_bounds_aux hρa hr.1 hr.2 hl' hu' hN'.1 hN'.2 hc₁
  have hqv : ∀ a : D, T < ‖a.val‖ → ∀ u ∈ ball (0 : ℂ) L, ‖qvec Q ρ h a u‖ ≤ Mq := by
    intro a ha u hu
    rw [qvec_def, norm_smul]; exact (hqb a ha u hu).2
  -- uniform vanishing (eq:uniformzero), by the normal-family argument
  have hU : ∀ ε > 0, ∃ t, t < 1 ∧ ∀ a : D, t < ‖a.val‖ →
      ∀ u ∈ closedBall (0 : ℂ) R, ‖Fker Q ρ h S a u 0‖ ≤ ε := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hseq : ∀ n : ℕ, ∃ a : D, max T (1 - 1 / ((n : ℝ) + 2)) < ‖a.val‖ ∧
        ∃ u ∈ closedBall (0 : ℂ) R, ε < ‖Fker Q ρ h S a u 0‖ := fun n =>
      hcon _ (max_lt hT1 (by have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                             linarith))
    choose a ha u hu hFu using hseq
    have hgood : ∀ n, T < ‖(a n).val‖ := fun n => (le_max_left _ _).trans_lt (ha n)
    have hlim : Tendsto (fun n => ‖(a n).val‖) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => 1 - 1 / ((n : ℝ) + 2))
        (h := fun _ => 1) ?_ tendsto_const_nhds (fun n => ((le_max_right _ _).trans_lt (ha n)).le)
        (fun n => (norm_lt_one_of_D (a n)).le)
      have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        refine (this.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    have hΩ : IsOpen (ball (0 : ℂ) L ×ˢ ball (0 : ℂ) L) := isOpen_ball.prod isOpen_ball
    have hGd : ∀ n, DifferentiableOn ℂ (Gker Q ρ h S (a n)) (ball 0 L ×ˢ ball 0 L) := fun n =>
      Gker_differentiableOn hrep hKc (hpos _) (ball_subset_closedBall.trans (hball _ (hgood n)))
        ((hh (a n) (hgood n)).1)
    have hGb : ∀ x ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) L, ∃ M, ∀ᶠ y in 𝓝 x,
        ∀ n, ‖Gker Q ρ h S (a n) y‖ ≤ M := fun x hx =>
      ⟨Mq * Mq * ‖S‖, by
        filter_upwards [hΩ.mem_nhds hx] with y hy n
        exact norm_Gker_le (hqv (a n) (hgood n)) y hy⟩
    obtain ⟨φ, hφ, G, hGdiff, hGlim⟩ := Complex.montel hΩ hGd hGb
    have hlimφ : Tendsto (fun n => ‖(a (φ n)).val‖) atTop (𝓝 1) :=
      hlim.comp hφ.tendsto_atTop
    -- `F(u, u) = 0` on the diagonal
    have hdiag0 : ∀ u ∈ ball (0 : ℂ) L, G (u, conj u) = 0 := by
      intro v hv
      have hmem : (v, conj v) ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) L := ⟨hv, conj_mem_ball hv⟩
      have h1 := hGlim.tendsto_at hmem
      refine tendsto_nhds_unique h1 ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ n, ‖Gker Q ρ h S (a (φ n)) (v, conj v)‖ ≤
          Mq * Mq * ‖Berezin Q S (toD (pt ρ (a (φ n)) v))‖ := by
        intro n
        simp only [Gker, Complex.conj_conj]
        rw [norm_Fker]
        have hq := (hqb (a (φ n)) (hgood _) v hv).2
        rw [Berezin]
        gcongr
      refine squeeze_zero (fun n => norm_nonneg _) hbd ?_
      rw [show (0 : ℝ) = Mq * Mq * 0 by ring]
      refine Tendsto.const_mul _ ?_
      rw [← tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
      intro ε' hε'
      obtain ⟨r, -, hr1, hr⟩ := hS ε' hε'
      have hev : ∀ᶠ n in atTop, r < (3 * ‖(a (φ n)).val‖ - 1) / 2 := by
        have : Tendsto (fun n => (3 * ‖(a (φ n)).val‖ - 1) / 2) atTop (𝓝 1) := by
          have := ((hlimφ.const_mul 3).sub_const 1).div_const 2
          norm_num at this
          exact this
        exact this.eventually (lt_mem_nhds hr1)
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
      refine ⟨n₀, fun n hn => ?_⟩
      rw [dist_zero_right]
      have hp := pt_mem_ball (hpos (a (φ n))) hv
      have hpD : pt ρ (a (φ n)) v ∈ D := hball _ (hgood _) (ball_subset_closedBall hp)
      refine hr _ ?_
      rw [toD_val hpD]
      exact (hn₀ n hn).trans_le (hesc _ (hgood _) _ (ball_subset_closedBall hp))
    have hG0 := eqOn_zero_of_conj_diagonal hGdiff hdiag0
    -- uniform convergence on the compact set `closedBall 0 R × {0}`
    have hK : IsCompact (closedBall (0 : ℂ) R ×ˢ ({0} : Set ℂ)) :=
      (isCompact_closedBall _ _).prod isCompact_singleton
    have hKΩ : closedBall (0 : ℂ) R ×ˢ ({0} : Set ℂ) ⊆ ball 0 L ×ˢ ball 0 L := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      refine ⟨(closedBall_subset_ball hRL) hx, ?_⟩
      rw [Set.mem_singleton_iff.mp hy]; exact mem_ball_self hL
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hGlim _ hKΩ hK
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).exists
    have hmemK : (u (φ n), (0 : ℂ)) ∈ closedBall (0 : ℂ) R ×ˢ ({0} : Set ℂ) :=
      ⟨hu (φ n), rfl⟩
    have := hn _ hmemK
    rw [hG0 _ (hKΩ hmemK), dist_zero_left] at this
    simp only [Gker, map_zero] at this
    exact absurd (hFu (φ n)) (not_lt.mpr this.le)
  -- conclusion with `v = 0` and `b = p_a(u)`
  obtain ⟨t, ht1, htU⟩ := hU (δ * m * m) (by positivity)
  refine ⟨max (max t T) (1 / 2), by positivity, max_lt (max_lt ht1 hT1) (by norm_num),
    fun a b ha hb => ?_⟩
  have hgood : T < ‖a.val‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ha
  have hta : t < ‖a.val‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt ha
  have hρa := hpos a
  set w : ℂ := ((ρ a)⁻¹ : ℂ) * (b.val - a.val) with hw
  have hwn : ‖w‖ = ‖b.val - a.val‖ / ρ a := by
    rw [hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρa]
    ring
  have hwR : w ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, hwn, div_le_iff₀ hρa]; linarith
  have hwL : w ∈ ball (0 : ℂ) L := closedBall_subset_ball hRL hwR
  have hptw : pt ρ a w = b.val := by
    rw [pt, hw, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρa.ne'), one_mul,
      add_sub_cancel]
  have hpt0 : pt ρ a 0 = a.val := by rw [pt, mul_zero, add_zero]
  have hF := htU a hta w hwR
  rw [norm_Fker, hptw, hpt0, toD_coe, toD_coe] at hF
  have h1 := (hqb a hgood w hwL).1
  have h2 := (hqb a hgood 0 (mem_ball_self hL)).1
  rw [hptw, toD_coe] at h1
  rw [hpt0, toD_coe] at h2
  set X := ‖qcoef ρ h a w‖ * ‖K Q b‖
  set Y := ‖qcoef ρ h a 0‖ * ‖K Q a‖
  set I := ‖inner ℂ (k Q b) (S (k Q a))‖
  have hI : 0 ≤ I := norm_nonneg _
  have : m * m * I ≤ δ * m * m := by
    calc m * m * I ≤ X * Y * I := by gcongr
      _ ≤ δ * m * m := hF
  have hmm : 0 < m * m := by positivity
  nlinarith

end AxlerZhengPaper.Analysis
