import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Riesz representation through the range of an operator

Let `D : T → H` be a linear map from a vector space into a Hilbert space and `ℓ` a linear
functional on `T` with `‖ℓ v‖ ≤ C ‖D v‖`. Then some `u ∈ H` with `‖u‖ ≤ C` represents `ℓ`
through `D`: `⟪u, D v⟫ = ℓ v` for every `v`. It can be taken in the closure of the range of
`D`, so `u` is orthogonal to every vector orthogonal to that range.

This is the functional-analytic core of Hörmander's L² method: the completion of `T` in the
norm `‖D v‖` is the closure of the range of `D`, and `u` is the Riesz representative there.
-/

open scoped InnerProductSpace

variable {𝕜 H T : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [AddCommGroup T] [Module 𝕜 T]

/-- PAPER: Main Axler Zheng.tex:81-100 (input to the weighted ∂̄ estimate)
Riesz representation of `ℓ` through `D`, with `‖u‖ ≤ C` and `u` in the closed range of `D`. -/
theorem exists_inner_eq_of_norm_le (D : T →ₗ[𝕜] H) (ℓ : T →ₗ[𝕜] 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hℓ : ∀ v, ‖ℓ v‖ ≤ C * ‖D v‖) :
    ∃ u : H, ‖u‖ ≤ C ∧ (∀ v, ⟪u, D v⟫_𝕜 = ℓ v) ∧
      ∀ w : H, (∀ v, ⟪w, D v⟫_𝕜 = 0) → ⟪w, u⟫_𝕜 = 0 := by
  set W := LinearMap.range D
  have hker : LinearMap.ker D ≤ LinearMap.ker ℓ := fun v hv => by
    have := hℓ v
    rw [LinearMap.mem_ker.1 hv, norm_zero, mul_zero] at this
    exact LinearMap.mem_ker.2 (norm_le_zero_iff.1 this)
  set ℓ' : W →ₗ[𝕜] 𝕜 :=
    (LinearMap.ker D).liftQ ℓ hker ∘ₗ D.quotKerEquivRange.symm.toLinearMap
  have hℓ' : ∀ v, ℓ' ⟨D v, LinearMap.mem_range_self D v⟩ = ℓ v := fun v => by
    simp only [ℓ', LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hb : ∀ w : W, ‖ℓ' w‖ ≤ C * ‖w‖ := by
    rintro ⟨w, v, rfl⟩
    rw [hℓ']
    exact hℓ v
  set f : StrongDual 𝕜 W := ℓ'.mkContinuous C hb
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq W f
  set K := W.topologicalClosure
  have : CompleteSpace K := W.isClosed_topologicalClosure.completeSpace_coe
  set u₀ := (InnerProductSpace.toDual 𝕜 H).symm g
  refine ⟨K.starProjection u₀, ?_, fun v => ?_, fun w hw => ?_⟩
  · calc ‖K.starProjection u₀‖ ≤ ‖u₀‖ := K.norm_starProjection_apply_le u₀
      _ = ‖g‖ := by simp [u₀]
      _ ≤ C := hgn ▸ LinearMap.mkContinuous_norm_le _ hC hb
  · have hK : D v ∈ K := W.le_topologicalClosure (LinearMap.mem_range_self D v)
    rw [Submodule.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.2 hK,
      InnerProductSpace.toDual_symm_apply]
    have := hg ⟨D v, LinearMap.mem_range_self D v⟩
    simp only at this
    rw [this]
    exact hℓ' v
  · have hS : W ≤ LinearMap.ker ((innerSL 𝕜 w : H →L[𝕜] 𝕜) : H →ₗ[𝕜] 𝕜) := by
      rintro _ ⟨v, rfl⟩
      simpa using hw v
    have := W.topologicalClosure_minimal hS (ContinuousLinearMap.isClosed_ker _)
      (K.starProjection_apply_mem u₀)
    simpa using this
