import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Products with compactly supported Lipschitz functions

If `h` is locally Lipschitz on an open set `Ω` of a proper metric space and `v` is Lipschitz with
compact support inside `Ω`, then `h * v` is Lipschitz on the whole space
(`LocallyLipschitzOn.lipschitzWith_mul`). Used to turn `e^ψ v`, for a locally Lipschitz weight `ψ`
and a test function `v`, into a compactly supported Lipschitz function.
-/

open Set Metric
open scoped NNReal

variable {E : Type*} [PseudoMetricSpace E] [ProperSpace E] {R : Type*} [NormedRing R]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
A function locally Lipschitz on an open set, times a Lipschitz function with compact support in that
set, is Lipschitz. -/
theorem LocallyLipschitzOn.lipschitzWith_mul {Ω : Set E} {h v : E → R}
    (hΩ : IsOpen Ω) (hh : LocallyLipschitzOn Ω h) {Cv : ℝ≥0} (hv : LipschitzWith Cv v)
    (hvc : HasCompactSupport v) (hvΩ : tsupport v ⊆ Ω) :
    ∃ C : ℝ≥0, LipschitzWith C fun x => h x * v x := by
  obtain ⟨δ, hδ, hδΩ⟩ := hvc.isCompact.exists_cthickening_subset_open hΩ hvΩ
  set K := tsupport v
  have hK' : IsCompact (cthickening δ K) := hvc.isCompact.cthickening
  obtain ⟨Ch, hCh⟩ := (hh.mono hδΩ).exists_lipschitzOnWith_of_compact hK'
  obtain ⟨Bh', hBh'⟩ := (hK'.image_of_continuousOn ((hh.mono hδΩ).continuousOn)).isBounded
    |>.exists_norm_le
  obtain ⟨Bv', hBv'⟩ := hv.continuous.bounded_above_of_compact_support hvc
  set Bh := max Bh' 0
  set Bv := max Bv' 0
  have hBh : ∀ y ∈ cthickening δ K, ‖h y‖ ≤ Bh := fun y hy =>
    (hBh' _ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hBv : ∀ y, ‖v y‖ ≤ Bv := fun y => (hBv' y).trans (le_max_left _ _)
  have hBh0 : 0 ≤ Bh := le_max_right _ _
  have hBv0 : 0 ≤ Bv := le_max_right _ _
  have hvz : ∀ y ∉ K, v y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  set C : ℝ := Ch * Bv + Bh * Cv + Bh * Bv / δ
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ x ∈ K, ∀ y, ‖h x * v x - h y * v y‖ ≤ C * dist x y := by
    intro x hx y
    have hxK : x ∈ cthickening δ K := self_subset_cthickening K hx
    have hd0 := dist_nonneg (x := x) (y := y)
    by_cases hy : y ∈ cthickening δ K
    · have e : h x * v x - h y * v y = (h x - h y) * v x + h y * (v x - v y) := by noncomm_ring
      rw [e]
      have h1 : ‖h x - h y‖ ≤ Ch * dist x y := by
        rw [← dist_eq_norm]; exact hCh.dist_le_mul x hxK y hy
      have h2 : ‖v x - v y‖ ≤ Cv * dist x y := by
        rw [← dist_eq_norm]; exact hv.dist_le_mul x y
      calc ‖(h x - h y) * v x + h y * (v x - v y)‖
          ≤ ‖h x - h y‖ * ‖v x‖ + ‖h y‖ * ‖v x - v y‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ (Ch * dist x y) * Bv + Bh * (Cv * dist x y) :=
            add_le_add (mul_le_mul h1 (hBv x) (norm_nonneg _) (by positivity))
              (mul_le_mul (hBh y hy) h2 (norm_nonneg _) hBh0)
        _ ≤ C * dist x y := by
            have : 0 ≤ Bh * Bv / δ * dist x y := by positivity
            have e2 : C * dist x y = (Ch * dist x y) * Bv + Bh * (Cv * dist x y) +
                Bh * Bv / δ * dist x y := by simp only [C]; ring
            rw [e2]; linarith
    · have hfar : δ < dist x y := by
        by_contra hle
        exact hy (mem_cthickening_of_dist_le y x δ K hx (by rw [dist_comm]; exact not_lt.1 hle))
      have hyK : y ∉ K := fun h' => hy (self_subset_cthickening K h')
      rw [hvz y hyK, mul_zero, sub_zero]
      calc ‖h x * v x‖ ≤ Bh * Bv := (norm_mul_le _ _).trans
            (mul_le_mul (hBh x hxK) (hBv x) (norm_nonneg _) hBh0)
        _ ≤ Bh * Bv / δ * dist x y := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
            exact mul_le_mul_of_nonneg_left hfar.le (by positivity)
        _ ≤ C * dist x y := by
            refine mul_le_mul_of_nonneg_right ?_ hd0
            have := mul_nonneg (NNReal.coe_nonneg Ch) hBv0
            have := mul_nonneg hBh0 (NNReal.coe_nonneg Cv)
            simp only [C]; linarith
  refine ⟨C.toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.coe_toNNReal _ hC0, dist_eq_norm]
  by_cases hx : x ∈ K
  · exact key x hx y
  · by_cases hy : y ∈ K
    · rw [norm_sub_rev, dist_comm]; exact key y hy x
    · rw [hvz x hx, hvz y hy, mul_zero, mul_zero, sub_zero, norm_zero]
      exact mul_nonneg hC0 dist_nonneg
