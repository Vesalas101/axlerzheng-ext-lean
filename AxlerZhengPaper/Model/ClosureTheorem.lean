import AxlerZhengPaper.Model.ClosureDefinitions
import AxlerZhengPaper.Model.Prior
import AxlerZhengPaper.Analysis.ClosureAssembly
import AxlerZhengPaper.Analysis.CompactToBerezinProof

/-!
# Theorem 2 — compactness in the norm-closed algebras

Both closures use the operator norm topology on `H Q →L[ℂ] H Q`.
The second assertion follows by containment of the algebraic Toeplitz algebra.
-/

namespace AxlerZhengPaper

open Analysis

/-- PAPER: Main Axler Zheng.tex:460-468
Theorem 2 for the norm closure of the class 𝒜_ρ of Lemma B. -/
theorem thm_closure (hprior : Prior) (Q : ℂ → ℝ) (hQ : W₀ Q)
    (ρ : D → ℝ) (hρ : AdmissibleScale Q ρ)
    (S : H Q →L[ℂ] H Q) (hS : S ∈ closure (A_rho Q ρ)) :
    IsCompactOperator S ↔ BoundaryZero (Berezin Q S) := by
  clear hprior
  exact ⟨boundaryZero_berezin_of_isCompactOperator hQ, compactOfClosure hQ hρ hS⟩

/-- PAPER: Main Axler Zheng.tex:460-470
Theorem 2 for the Toeplitz algebra 𝔗, the norm closure of the algebraic
Toeplitz algebra. Its statement is independent of the choice of scale. -/
theorem thm_closure_toeplitz (hprior : Prior) (Q : ℂ → ℝ) (hQ : W₀ Q)
    (S : H Q →L[ℂ] H Q) (hS : S ∈ closure {T | T_alg Q T}) :
    IsCompactOperator S ↔ BoundaryZero (Berezin Q S) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, AdmissibleScale Q ρ := hQ.2.2
  let _ := (bergmanComplete hQ).1
  have hsub : {T | T_alg Q T} ⊆ A_rho Q ρ := by
    rw [A_rho_eq_schurAlgebra hQ hρ]
    exact fun _ hT => tAlg_mem_schurAlgebra hQ hρ hT
  exact thm_closure hprior Q hQ ρ hρ S (closure_mono hsub hS)

#print axioms thm_closure
#print axioms thm_closure_toeplitz

end AxlerZhengPaper
