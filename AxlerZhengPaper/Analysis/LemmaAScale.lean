import AxlerZhengPaper.Analysis.TheoremProof

/-!
# Local geometry of the scale near the boundary

For `ρ ∈ 𝓛₀`: `ρ(a)/(1 - |a|) → 0` at the boundary (eq:boundary), and for each fixed
`L > 0` the disks `closedBall a (ρ(a) L)` eventually lie in `D`, escape to the boundary
uniformly, and carry scale ratios uniformly close to one (eq:localratio).
-/

noncomputable section
open Metric

namespace AxlerZhengPaper.Analysis

theorem norm_lt_one_of_D (z : D) : ‖z.val‖ < 1 := by
  simpa [D, mem_ball, dist_zero_right] using z.2

/-- INTERNAL: A compact subset of the disk lies in a smaller closed disk.
TEXLINE: Main Axler Zheng.tex:60 -/
theorem exists_norm_le_of_isCompact {E : Set D} (hE : IsCompact E) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ E, ‖z.val‖ ≤ r := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, one_pos, by simp⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hE.exists_isMaxOn hne
    (continuous_norm.comp continuous_subtype_val).continuousOn
  exact ⟨‖z₀.val‖, norm_nonneg _, norm_lt_one_of_D z₀, fun z hz => hmax hz⟩

/-- PAPER: Main Axler Zheng.tex:60-66 (eq:boundary)
For every `ε > 0`, `ρ(a) ≤ ε (1 - |a|)` near the boundary. -/
theorem scale_le_mul_one_sub {ρ : D → ℝ} (hl : L₀ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ a : D, t < ‖a.val‖ → ρ a ≤ ε * (1 - ‖a.val‖) := by
  obtain ⟨E, hE, hEl⟩ := hl.2.2 ε hε
  obtain ⟨r, hr0, hr1, hrE⟩ := exists_norm_le_of_isCompact hE
  refine ⟨r, hr0, hr1, fun a ha => ?_⟩
  have ha1 := norm_lt_one_of_D a
  have ha0 : 0 < ‖a.val‖ := hr0.trans_lt ha
  have haE : a ∉ E := fun h => absurd ha (not_lt.mpr (hrE a h))
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r', -, hr'1, hr'⟩ := hl.2.1 η hη
  set m := max ‖a.val‖ r' with hm
  have hm1 : m < 1 := max_lt ha1 hr'1
  set s := (m + 1) / 2 with hs
  have hms : m < s := by linarith
  have hs1 : s < 1 := by linarith
  have has : ‖a.val‖ < s := (le_max_left _ _).trans_lt hms
  set w : ℂ := ((s / ‖a.val‖ : ℝ) : ℂ) * a.val with hw
  have hwn : ‖w‖ = s := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by linarith) ha0), div_mul_cancel₀ _ ha0.ne']
  have hwD : w ∈ D := by simpa [D, mem_ball, dist_zero_right, hwn] using hs1
  set w' : D := ⟨w, hwD⟩
  have hw'E : w' ∉ E := fun h => by
    have := hrE w' h
    simp only [w', hwn] at this
    linarith
  have hdist : ‖a.val - w‖ = s - ‖a.val‖ := by
    have : a.val - w = ((1 - s / ‖a.val‖ : ℝ) : ℂ) * a.val := by
      rw [hw]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
    · field_simp; ring
    · rw [sub_nonpos, le_div_iff₀ ha0]; linarith
  have hlip := hEl a w' haE hw'E
  have hρw : ‖ρ w'‖ < η := hr' w' (by
    show r' < ‖w‖
    rw [hwn]; exact (le_max_right _ _).trans_lt hms)
  rw [Real.norm_eq_abs] at hρw
  change |ρ a - ρ w'| ≤ ε * ‖a.val - w‖ at hlip
  rw [hdist] at hlip
  have h1 := (abs_le.mp hlip).2
  have h2 := (abs_lt.mp hρw).2
  nlinarith

/-- PAPER: Main Axler Zheng.tex:63-79 (containment, escape and eq:localratio)
For fixed `L > 0`, `ε > 0` and `s < 1`: near the boundary the closed disk of radius
`ρ(a) L` about `a` lies in `D`, its points have modulus `> s`, and
`|ρ(z) - ρ(a)| ≤ ε L ρ(a)` on it. -/
theorem scale_local {ρ : D → ℝ} (hl : L₀ ρ) {L ε s : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hs : s < 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ a : D, t < ‖a.val‖ →
      closedBall a.val (ρ a * L) ⊆ D ∧
      (∀ z ∈ closedBall a.val (ρ a * L), s < ‖z‖) ∧
      ∀ z : D, ‖z.val - a.val‖ ≤ ρ a * L → |ρ z - ρ a| ≤ ε * L * ρ a := by
  obtain ⟨t₁, ht₁0, ht₁1, ht₁⟩ := scale_le_mul_one_sub hl (ε := 1 / (2 * L)) (by positivity)
  obtain ⟨E, hE, hEl⟩ := hl.2.2 ε hε
  obtain ⟨r, hr0, hr1, hrE⟩ := exists_norm_le_of_isCompact hE
  refine ⟨max t₁ (max ((2 * s + 1) / 3) ((2 * r + 1) / 3)), le_max_of_le_left ht₁0,
    max_lt ht₁1 (max_lt (by linarith) (by linarith)), fun a ha => ?_⟩
  have ha1 := norm_lt_one_of_D a
  have hat₁ : t₁ < ‖a.val‖ := (le_max_left _ _).trans_lt ha
  have has : (2 * s + 1) / 3 < ‖a.val‖ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ha
  have har : (2 * r + 1) / 3 < ‖a.val‖ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ha
  have hρL : ρ a * L ≤ (1 - ‖a.val‖) / 2 := by
    have := ht₁ a hat₁
    calc ρ a * L ≤ 1 / (2 * L) * (1 - ‖a.val‖) * L := by gcongr
      _ = (1 - ‖a.val‖) / 2 := by field_simp
  have hlow : ∀ z ∈ closedBall a.val (ρ a * L), (3 * ‖a.val‖ - 1) / 2 ≤ ‖z‖ := by
    intro z hz
    have h1 := mem_closedBall_iff_norm.mp hz
    have h2 := norm_sub_norm_le a.val z
    rw [norm_sub_rev] at h2
    linarith
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := mem_closedBall_iff_norm.mp hz
    have h2 : ‖z‖ ≤ ‖a.val‖ + ‖z - a.val‖ := by
      have := norm_add_le (z - a.val) a.val
      rw [sub_add_cancel] at this; linarith
    simp only [D, mem_ball, dist_zero_right]
    linarith
  · linarith [hlow z hz]
  · have hz' : z.val ∈ closedBall a.val (ρ a * L) := mem_closedBall_iff_norm.mpr hz
    have hzE : z ∉ E := fun h => by
      have := hrE z h; have := hlow _ hz'; linarith
    have haE : a ∉ E := fun h => by have := hrE a h; linarith
    have := hEl z a hzE haE
    calc |ρ z - ρ a| ≤ ε * ‖z.val - a.val‖ := this
      _ ≤ ε * (ρ a * L) := by gcongr
      _ = ε * L * ρ a := by ring

end AxlerZhengPaper.Analysis
