import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The chain distance with density `1/ρ`

For a positive function `ρ` on a pseudometric space `X`, the cost of a step from `x` to `y` is
`dist x y / min (ρ x) (ρ y)`, and the chain distance `chainDist ρ x y` is the infimum of the
total cost of finite chains `x = z₀, z₁, …, zₙ = y`. It is a discrete version of the length
distance `d_ρ(x, y) = inf ∫ |γ'| / ρ(γ)` over paths `γ` from `x` to `y`.

It has the properties that the proofs of the kernel estimates (6) and (7) use:

* it vanishes on the diagonal, is nonnegative and satisfies the triangle inequality
  (`chainDist_self`, `chainDist_nonneg`, `chainDist_triangle`);
* a single step bounds it, `chainDist ρ x y ≤ dist x y / min (ρ x) (ρ y)` (`chainDist_le_step`);
  hence `|chainDist ρ x a − chainDist ρ y a| ≤ dist x y / min (ρ x) (ρ y)`
  (`abs_chainDist_sub_le`), the local gradient bound `1/ρ`;
* if `ρ y ≤ ρ e + ε dist y e` for `dist y e < η`, then every chain ending at `e` costs at least
  `ε⁻¹ log (1 + ε min (dist x e) η / ρ e)` (`log_le_chainDist`). This is the discrete form of
  integrating `1/(ρ(e) + εt)` over the last `η` units of a path, used for the growth bound (G) in
  `Analysis/DistanceWeight.lean`.
-/

open Metric

namespace ChainDist

variable {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ)

/-- The cost of one step of a chain. -/
noncomputable def step (x y : X) : ℝ := dist x y / min (ρ x) (ρ y)

/-- The total cost of the chain `x, l₁, l₂, …`. -/
noncomputable def cost : X → List X → ℝ
  | _, [] => 0
  | x, y :: l => step ρ x y + cost y l

/-- The endpoint of the chain `x, l₁, l₂, …`. -/
def last : X → List X → X
  | x, [] => x
  | _, y :: l => last y l

/-- PAPER: Main Axler Zheng.tex:87-96 (the path distance `d_ρ`)
The chain distance with density `1/ρ`: the infimum of the costs of chains from `x` to `y`. -/
noncomputable def chainDist (x y : X) : ℝ := sInf (cost ρ x '' {l | last x l = y})

variable {ρ}

theorem step_comm (x y : X) : step ρ x y = step ρ y x := by
  rw [step, step, dist_comm, min_comm]

theorem step_nonneg (hρ : ∀ x, 0 < ρ x) (x y : X) : 0 ≤ step ρ x y :=
  div_nonneg dist_nonneg (le_min (hρ x).le (hρ y).le)

theorem cost_nonneg (hρ : ∀ x, 0 < ρ x) : ∀ (x : X) (l : List X), 0 ≤ cost ρ x l
  | _, [] => le_rfl
  | x, y :: l => add_nonneg (step_nonneg hρ x y) (cost_nonneg hρ y l)

omit [PseudoMetricSpace X] in
theorem last_append : ∀ (x : X) (l₁ l₂ : List X), last x (l₁ ++ l₂) = last (last x l₁) l₂
  | _, [], _ => rfl
  | _, y :: l₁, l₂ => last_append y l₁ l₂

theorem cost_append : ∀ (x : X) (l₁ l₂ : List X),
    cost ρ x (l₁ ++ l₂) = cost ρ x l₁ + cost ρ (last x l₁) l₂
  | _, [], _ => by simp [cost, last]
  | x, y :: l₁, l₂ => by
    simp only [List.cons_append, cost, last]
    rw [cost_append y l₁ l₂]; ring

theorem cost_image_nonempty (x y : X) : (cost ρ x '' {l | last x l = y}).Nonempty :=
  ⟨_, [y], rfl, rfl⟩

theorem cost_image_bddBelow (hρ : ∀ x, 0 < ρ x) (x y : X) :
    BddBelow (cost ρ x '' {l | last x l = y}) :=
  ⟨0, by rintro _ ⟨l, -, rfl⟩; exact cost_nonneg hρ x l⟩

theorem chainDist_le_cost (hρ : ∀ x, 0 < ρ x) {x y : X} {l : List X} (hl : last x l = y) :
    chainDist ρ x y ≤ cost ρ x l :=
  csInf_le (cost_image_bddBelow hρ x y) ⟨l, hl, rfl⟩

theorem chainDist_nonneg (hρ : ∀ x, 0 < ρ x) (x y : X) : 0 ≤ chainDist ρ x y :=
  le_csInf (cost_image_nonempty x y) (by rintro _ ⟨l, -, rfl⟩; exact cost_nonneg hρ x l)

theorem chainDist_self (hρ : ∀ x, 0 < ρ x) (x : X) : chainDist ρ x x = 0 :=
  le_antisymm (chainDist_le_cost (l := []) hρ rfl) (chainDist_nonneg hρ x x)

/-- PAPER: Main Axler Zheng.tex:87-96 (a short straight segment) -/
theorem chainDist_le_step (hρ : ∀ x, 0 < ρ x) (x y : X) :
    chainDist ρ x y ≤ step ρ x y := by
  have := chainDist_le_cost (l := [y]) hρ (x := x) (y := y) rfl
  simpa [cost] using this

/-- PAPER: Main Axler Zheng.tex:87-96 (the triangle inequality) -/
theorem chainDist_triangle (hρ : ∀ x, 0 < ρ x) (x y z : X) :
    chainDist ρ x z ≤ chainDist ρ x y + chainDist ρ y z := by
  have h1 : ∀ l₁ : List X, last x l₁ = y → chainDist ρ x z - cost ρ x l₁ ≤ chainDist ρ y z := by
    intro l₁ hl₁
    refine le_csInf (cost_image_nonempty y z) ?_
    rintro _ ⟨l₂, hl₂, rfl⟩
    have := chainDist_le_cost hρ (l := l₁ ++ l₂) (x := x) (y := z)
      (by rw [last_append, hl₁, hl₂])
    rw [cost_append, hl₁] at this
    linarith
  have h2 : chainDist ρ x z - chainDist ρ y z ≤ chainDist ρ x y := by
    refine le_csInf (cost_image_nonempty x y) ?_
    rintro _ ⟨l₁, hl₁, rfl⟩
    have := h1 l₁ hl₁
    linarith
  linarith

/-- PAPER: Main Axler Zheng.tex:87-96 (gradient at most 1/ρ)
The chain distance to a fixed point changes by at most one step cost. -/
theorem abs_chainDist_sub_le (hρ : ∀ x, 0 < ρ x) (x y a : X) :
    |chainDist ρ x a - chainDist ρ y a| ≤ step ρ x y := by
  have h1 := chainDist_triangle hρ x y a
  have h2 := chainDist_triangle hρ y x a
  have h3 := chainDist_le_step hρ x y
  have h4 := chainDist_le_step hρ y x
  rw [step_comm] at h4
  rw [abs_le]; constructor <;> linarith

/-- The one-step estimate behind `log_le_chainDist`. -/
theorem log_step_le {A ε η rx ry Δ ρy : ℝ} (hA : 0 < A) (hε : 0 < ε) (hη : 0 ≤ η)
    (hrx0 : 0 ≤ rx) (hry : 0 ≤ ry) (hrx : rx ≤ ry + Δ) (hΔ : 0 ≤ Δ) (hρy : 0 < ρy)
    (hloc : ry < η → ρy ≤ A + ε * ry) :
    Real.log (1 + ε * min rx η / A) / ε ≤
      Δ / ρy + Real.log (1 + ε * min ry η / A) / ε := by
  have h0 : 0 ≤ Δ / ρy := div_nonneg hΔ hρy.le
  have hpos : ∀ m : ℝ, 0 ≤ m → 0 < 1 + ε * m / A := fun m hm => by positivity
  rcases le_or_gt η ry with hηr | hηr
  · rw [min_eq_right hηr]
    have : Real.log (1 + ε * min rx η / A) ≤ Real.log (1 + ε * η / A) := by
      refine Real.log_le_log (hpos _ (le_min hrx0 hη)) ?_
      have : ε * min rx η / A ≤ ε * η / A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le) hA.le
      linarith
    have := div_le_div_of_nonneg_right this hε.le
    linarith
  · rw [min_eq_left hηr.le]
    have hρle := hloc hηr
    set m := min rx η with hm
    have hm0 : 0 ≤ m := le_min hrx0 hη
    have hmle : m ≤ ry + Δ := (min_le_left _ _).trans hrx
    have hB : 0 < A + ε * ry := by positivity
    have hq := hpos ry hry
    have hp := hpos m hm0
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at hlog
    have hrat : (1 + ε * m / A) / (1 + ε * ry / A) - 1 = ε * (m - ry) / (A + ε * ry) := by
      field_simp; ring
    rw [hrat] at hlog
    have hstep : ε * (m - ry) / (A + ε * ry) ≤ ε * (Δ / ρy) := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      rcases le_or_gt (m - ry) 0 with h | h
      · exact (div_nonpos_of_nonpos_of_nonneg h hB.le).trans h0
      · calc (m - ry) / (A + ε * ry) ≤ Δ / (A + ε * ry) :=
              div_le_div_of_nonneg_right (by linarith) hB.le
          _ ≤ Δ / ρy := div_le_div_of_nonneg_left hΔ hρy hρle
    have : Real.log (1 + ε * m / A) - Real.log (1 + ε * ry / A) ≤ ε * (Δ / ρy) :=
      hlog.trans hstep
    have := div_le_div_of_nonneg_right this hε.le
    rw [sub_div, mul_div_cancel_left₀ _ hε.ne'] at this
    linarith

/-- PAPER: Main Axler Zheng.tex:87-96 (input to the growth bound (G))
**Logarithmic lower bound.** If `ρ y ≤ ρ e + ε dist y e` whenever `dist y e < η`, then
`chainDist ρ x e ≥ ε⁻¹ log (1 + ε min (dist x e) η / ρ e)`. -/
theorem log_le_chainDist (hρ : ∀ x, 0 < ρ x) {e : X} {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    (hloc : ∀ y, dist y e < η → ρ y ≤ ρ e + ε * dist y e) (x : X) :
    Real.log (1 + ε * min (dist x e) η / ρ e) / ε ≤ chainDist ρ x e := by
  have key : ∀ (l : List X) (x : X), last x l = e →
      Real.log (1 + ε * min (dist x e) η / ρ e) / ε ≤ cost ρ x l := by
    intro l
    induction l with
    | nil =>
      intro x hx
      simp only [last] at hx
      subst hx
      simp [cost, min_eq_left hη]
    | cons y l ih =>
      intro x hx
      simp only [last] at hx
      have h := ih y hx
      simp only [cost]
      have hs : dist x y / ρ y ≤ step ρ x y :=
        div_le_div_of_nonneg_left dist_nonneg (lt_min (hρ x) (hρ y)) (min_le_right _ _)
      have := log_step_le (rx := dist x e) (ry := dist y e) (Δ := dist x y) (hρ e) hε hη
        dist_nonneg dist_nonneg (by linarith [dist_triangle x y e]) dist_nonneg (hρ y)
        (fun h => hloc y h)
      linarith
  refine le_csInf (cost_image_nonempty x e) ?_
  rintro _ ⟨l, hl, rfl⟩
  exact key l x hl

end ChainDist
