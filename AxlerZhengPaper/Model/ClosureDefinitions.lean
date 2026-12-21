import AxlerZhengPaper.Model.Prelude

/-!
# The localized operator class for Theorem 2

All kernels are evaluated on the disk itself. The measure on the subtype
`D` is the pullback of normalized area `dA` along the inclusion into ℂ.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

namespace AxlerZhengPaper

/-- PAPER: Main Axler Zheng.tex:54-59
The conditions on the particular scale ρ witnessing the existential in `W₀ Q`. -/
def AdmissibleScale (Q : ℂ → ℝ) (ρ : D → ℝ) : Prop :=
  (∀ z, 0 < ρ z) ∧ L₀ ρ ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : D,
      c * ρ z ≤ 1 / Real.sqrt (Laplacian.laplacian Q z.val) ∧
      1 / Real.sqrt (Laplacian.laplacian Q z.val) ≤ C * ρ z

/-- PAPER: Main Axler Zheng.tex:104-110
The Schur norm takes pointwise suprema of absolute row and column integrals.
The value ⊤ allows either supremum to be infinite. -/
def schurNorm (F : D → D → ℂ) : ℝ≥0∞ :=
  max (⨆ z : D, ∫⁻ η, ‖F z η‖ₑ ∂(dA.comap (Subtype.val : D → ℂ)))
      (⨆ η : D, ∫⁻ z, ‖F z η‖ₑ ∂(dA.comap (Subtype.val : D → ℂ)))

/-- PAPER: Main Axler Zheng.tex:120-123
In (BS), √ω = exp(−Q). Lean's inner product is linear in its second argument. -/
def B_S (Q : ℂ → ℝ) (S : H Q →L[ℂ] H Q) (z η : D) : ℂ :=
  (Real.exp (-Q z.val) * Real.exp (-Q η.val) : ℝ) • inner ℂ (K Q z) (S (K Q η))

/-- PAPER: Main Axler Zheng.tex:124-127
The symmetric region (ER) for radius R, with complement relative to D × D. -/
def E_R (ρ : D → ℝ) (R : ℝ) : Set (D × D) :=
  {p | ‖p.1.val - p.2.val‖ ≤ R * min (ρ p.1) (ρ p.2)}

/-- PAPER: Main Axler Zheng.tex:224-231
Lemma B's class 𝒜_ρ. The kernel in the limit is B_S multiplied by the
indicator of the complement of E_R. The limit uses real radii tending to +∞. -/
def A_rho (Q : ℂ → ℝ) (ρ : D → ℝ) : Set (H Q →L[ℂ] H Q) :=
  {S | schurNorm (B_S Q S) < ⊤ ∧
    Tendsto (fun R : ℝ => schurNorm (fun z η =>
      if (z, η) ∈ E_R ρ R then 0 else B_S Q S z η)) atTop (𝓝 0)}

end AxlerZhengPaper
