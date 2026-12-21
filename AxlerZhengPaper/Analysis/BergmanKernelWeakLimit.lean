module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak convergence of normalized Bergman kernels on the unit disk -/

public section
noncomputable section
open MeasureTheory Filter Topology Metric NormedSpace

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:426-430
Normalization gives a vector of norm at most one, including at zero. -/
theorem norm_normalize_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ‖normalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (norm_normalize hx).le

/-- PAPER: Main Axler Zheng.tex:426
Multiplication by the coordinate powers converges strongly to zero on L²
for any measure concentrated on the open unit disk. -/
theorem tendsto_norm_disk_pow_mul {μ : Measure ℂ} (hμ : ∀ᵐ w ∂μ, ‖w‖ < 1)
    (f : Lp ℂ 2 μ) (u : ℕ → Lp ℂ 2 μ)
    (hu : ∀ n, ⇑(u n) =ᵐ[μ] fun w => w ^ n * f w) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => inner ℂ (u n) (u n)) atTop (𝓝 0) := by
    simp only [L2.inner_def]
    rw [← integral_zero ℂ ℂ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun w => ‖f w‖ ^ 2)
      (fun n => (L2.integrable_inner (𝕜 := ℂ) (u n) (u n)).aestronglyMeasurable)
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)) ?_ ?_
    · intro n
      filter_upwards [hμ, hu n] with w hw he
      have hb : ‖u n w‖ ≤ ‖f w‖ := by
        rw [he, norm_mul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw.le)
      rw [sq]
      exact (norm_inner_le_norm _ _).trans (mul_self_le_mul_self (norm_nonneg _) hb)
    · filter_upwards [hμ, ae_all_iff.mpr hu] with w hw he
      have ht : Tendsto (fun n => u n w) atTop (𝓝 0) := by
        simp only [he]
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw).mul_const (f w)
      simpa only [inner_zero_left] using ht.inner (𝕜 := ℂ) ht
  simpa only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_zero, Real.sqrt_zero]
    using hlim.norm.sqrt

/-- PAPER: Main Axler Zheng.tex:426-430
For a weighted Bergman space on the disk, normalized reproducing kernels
tend weakly to zero at the boundary. The measure may be arbitrary on the
disk. Bounded evaluations are expressed by their Riesz representatives K.
The filter formulation includes every sequence approaching the boundary. -/
theorem tendsto_normalized_bergman_kernel_weakly {μ : Measure ℂ}
    (hμ : ∀ᵐ w ∂μ, ‖w‖ < 1) (A : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace A]
    (hA : ∀ f : Lp ℂ 2 μ, f ∈ A ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ⇑f =ᵐ[μ] g)
    (K : ball (0 : ℂ) 1 → A)
    (hK : ∀ (f : A) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 1) →
      ⇑f.val =ᵐ[μ] g → ∀ z, inner ℂ (K z) f = g z.val)
    {ι : Type*} {l : Filter ι} (z : ι → ball (0 : ℂ) 1)
    (hz : Tendsto (fun i => ‖(z i).val‖) l (𝓝 1)) (φ : A →L[ℂ] ℂ) :
    Tendsto (fun i => φ (normalize (K (z i)))) l (𝓝 0) := by
  let f := (InnerProductSpace.toDual ℂ A).symm φ
  obtain ⟨g, hg, he⟩ := (hA _).mp f.property
  let p (n : ℕ) (w : ℂ) := w ^ n * f.val w
  have hp (n : ℕ) : MemLp (p n) 2 μ := by
    refine (Lp.memLp f.val).mono
      ((measurable_id.pow_const n).aestronglyMeasurable.mul (Lp.memLp f.val).aestronglyMeasurable) ?_
    filter_upwards [hμ] with w hw
    simp only [p, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw.le)
  let u (n : ℕ) := (hp n).toLp (p n)
  have hu (n) : ⇑(u n) =ᵐ[μ] p n := (hp n).coeFn_toLp
  have hrep (n) : ⇑(u n) =ᵐ[μ] fun w => w ^ n * g w := by
    filter_upwards [hu n, he] with w hw hw'
    simp only [hw, p, hw']
  have hd (n : ℕ) : DifferentiableOn ℂ (fun w => w ^ n * g w) (ball 0 1) :=
    (differentiableOn_id.pow n).mul hg
  let v (n : ℕ) : A := ⟨u n, (hA _).mpr ⟨_, hd n, hrep n⟩⟩
  have hbound (n : ℕ) (a : ball (0 : ℂ) 1) :
      ‖a.val‖ ^ n * ‖φ (normalize (K a))‖ ≤ ‖u n‖ := by
    calc
      _ = ‖inner ℂ (normalize (K a)) (v n)‖ := by
        rw [← show inner ℂ f (normalize (K a)) = φ (normalize (K a)) from
          InnerProductSpace.toDual_symm_apply, norm_inner_symm (𝕜 := ℂ) f]
        unfold NormedSpace.normalize
        rw [inner_smul_left_eq_smul, inner_smul_left_eq_smul,
          hK f g hg he, hK (v n) _ (hd n) (hrep n), norm_smul, norm_smul,
          norm_mul, norm_pow, mul_left_comm]
      _ ≤ ‖u n‖ := (norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg (v n)) (norm_normalize_le_one _))
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := ((tendsto_norm_disk_pow_mul hμ f.val u hu).eventually
    (gt_mem_nhds (half_pos hε))).exists
  have ht : Tendsto (fun i => ‖(z i).val‖ ^ n) l (𝓝 1) := by
    simpa using hz.pow n
  filter_upwards [ht.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hb := hbound n (z i)
  by_contra! h
  have h' := mul_le_mul hi.le h hε.le (pow_nonneg (norm_nonneg _) n)
  linarith

end AxlerZhengPaper.Analysis
