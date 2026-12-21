module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

public section
open Filter Topology

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:430
A compact operator sends a bounded weakly null sequence to a norm-null
sequence. More generally, eventual boundedness along any filter suffices. -/
theorem tendsto_zero_of_isCompactOperator_of_weakly_null
    {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {S : E →L[𝕜] F} (hS : IsCompactOperator S)
    {l : Filter ι} {u : ι → E} {R : ℝ} (hb : ∀ᶠ i in l, ‖u i‖ ≤ R)
    (hw : ∀ φ : E →L[𝕜] 𝕜, Tendsto (fun i => φ (u i)) l (𝓝 0)) :
    Tendsto (fun i => S (u i)) l (𝓝 0) := by
  have h : IsCompactOperator S.toLinearMap := hS
  obtain ⟨K, hK, hsub⟩ := h.image_closedBall_subset_compact R
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hb] with i hi
    exact hsub ⟨u i, by simpa using hi, rfl⟩
  · intro y _ hy
    -- Every norm cluster point is annihilated by a norming functional.
    obtain ⟨φ, _, hφ⟩ := exists_dual_vector'' 𝕜 y
    have hc := hy.tendsto_comp (φ.continuous.tendsto y)
    have hzero : φ y = 0 := eq_of_nhds_neBot (hc.clusterPt.mono (hw (φ.comp S)))
    rw [hφ] at hzero
    exact norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp hzero)

end AxlerZhengPaper.Analysis
