import AxlerZhengPaper.Model.ClosureDefinitions
import AxlerZhengPaper.Analysis.LemmaBAlgebra

open Filter
open scoped ENNReal Topology Classical

namespace AxlerZhengPaper.Analysis

/-- PAPER: Main Axler Zheng.tex:54-59. Both predicates record the same witness. -/
theorem admissibleScale_iff {Q : ℂ → ℝ} {ρ : D → ℝ} :
    AdmissibleScale Q ρ ↔ ScaleFor Q ρ := Iff.rfl

/-- PAPER: Main Axler Zheng.tex:104-110. Unpack both suprema. -/
theorem schurNorm_le_iff (F : D → D → ℂ) (a : ℝ) :
    schurNorm F ≤ ENNReal.ofReal a ↔ SchurBound F a := by
  simp only [schurNorm, SchurBound, max_le_iff, iSup_le_iff]

/-- PAPER: Main Axler Zheng.tex:224-231,460-461. The norm and tail limit
give exactly the carrier used in Lemma B. -/
theorem A_rho_eq_schurAlgebra {Q : ℂ → ℝ} [CompleteSpace (H Q)] (hQ : W₀ Q)
    {ρ : D → ℝ} (hρ : AdmissibleScale Q ρ) :
    A_rho Q ρ = (schurAlgebra hQ (admissibleScale_iff.mp hρ) : Set (H Q →L[ℂ] H Q)) := by
  ext S
  rw [SetLike.mem_coe, mem_schurAlgebra_iff]
  let F := weightedOpKernel Q S
  change (schurNorm F < ⊤ ∧
    Tendsto (fun R => schurNorm (kernelTail ρ R F)) atTop (𝓝 0)) ↔ _
  apply and_congr
  · constructor
    · intro h
      refine ⟨(schurNorm F).toReal + 1, by positivity, (schurNorm_le_iff F _).mp ?_⟩
      exact (ENNReal.ofReal_toReal h.ne).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
    · rintro ⟨a, _, ha⟩
      exact ((schurNorm_le_iff F a).mpr ha).trans_lt ENNReal.ofReal_lt_top
  · constructor
    · intro h ε hε
      obtain ⟨R, hR, hlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))).exists
      exact ⟨R, hR, (schurNorm_le_iff _ ε).mp hlt.le⟩
    · intro h
      refine tendsto_order.2 ⟨fun x hx => (not_lt_of_ge bot_le hx).elim, fun b hb => ?_⟩
      obtain ⟨c, hc, hcb⟩ := exists_between hb
      obtain ⟨r, _, hr⟩ := h c.toReal (ENNReal.toReal_pos hc.ne' (hcb.trans_le le_top).ne)
      filter_upwards [eventually_ge_atTop r] with R hR
      exact ((schurNorm_le_iff _ _).mpr
        (SchurBound.tail_mono hρ.1 (F := F) hr hR)).trans_lt
          (by rwa [ENNReal.ofReal_toReal (hcb.trans_le le_top).ne])

#print axioms admissibleScale_iff
#print axioms schurNorm_le_iff
#print axioms A_rho_eq_schurAlgebra

end AxlerZhengPaper.Analysis
