/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Universe
public import GrowthGap.LogSquaredRelative

/-! Gupta's log-squared theorem, at real radii and arbitrary universe levels.
The relative estimate uses the size of the entire symmetric marking. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G] {R : ℝ}

/-- Converting real to integer radii in the log-squared estimate. -/
theorem criterion_squared (big : 16 ≤ R) :
    SmallCriterion ⌊R⌋₊ ((log R)^2 / 10^223) := by
  have np : (16:ℕ) ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using big)
  have hi : R ≤ (⌊R⌋₊:ℝ)^2 := by
    have n : (16:ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast np
    nlinarith [Nat.lt_floor_add_one R]
  have lp := log_nonneg (show (1:ℝ) ≤ R by linarith)
  have l := log_le_log (by linarith : 0 < R) hi
  rw [log_pow] at l
  norm_num at l
  have e : (log R)^2 / 10^223 ≤ (log ⌊R⌋₊)^2 / 10^222 := by
    linarith only [pow_le_pow_left₀ lp l 2,sq_nonneg (log ⌊R⌋₊)]
  intro F i d S one symm gen cap
  obtain ⟨H,fi,nil⟩ := BGT.logSquaredGrowthRelative F S one symm gen ⌊R⌋₊ np
    (cap.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr e) (Nat.cast_nonneg _)))
  exact ⟨H,nil,fi⟩

/-- Strict uniform growth relative to the initial marking. -/
theorem growth_squared_relative (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤) (nv : ¬Group.IsVirtuallyNilpotent G)
    (big : 16 ≤ R) :
    exp ((log R)^2 / 10^223) * (marking A).card < ((ball A R).card : ℝ) := by
  exact lt_of_not_ge (fun cap => nv ((criterion_squared big).any_universe A top cap))

/-- The logarithmic version of the relative estimate. -/
theorem growth_squared_log_ratio (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤) (nv : ¬Group.IsVirtuallyNilpotent G)
    (big : 16 ≤ R) :
    (log R)^2 / 10^223 < log (((ball A R).card : ℝ) / (marking A).card) := by
  have p : (0:ℝ) < (marking A).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,mark_unit A⟩)
  have h := (lt_div_iff₀ p).mpr (growth_squared_relative A top nv big)
  exact (lt_log_iff_exp_lt ((exp_pos _).trans h)).mpr h

theorem size_at_least_two (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤) (nv : ¬Group.IsVirtuallyNilpotent G)
    (big : 1 ≤ R) : 2 ≤ (ball A R).card := by
  classical
  have non : ∃ x ∈ marking A, x ≠ 1 := by
    by_contra! h
    have cl : Subgroup.closure (marking A : Set G) ≤ ⊥ :=
      (Subgroup.closure_le _).mpr fun x hx => Subgroup.mem_bot.mpr (h x hx)
    rw [mark_gen A top] at cl
    have t : (⊥ : Subgroup G) = ⊤ := top_unique cl
    have fi : (⊥ : Subgroup G).FiniteIndex := by rw [t]; infer_instance
    exact nv ⟨⊥,inferInstance,fi⟩
  obtain ⟨x,hx,ne⟩ := non
  have sub : marking A ⊆ ball A R := by
    have h := pow_subset_pow_right (mark_unit A) (Nat.floor_pos.mpr big)
    simpa only [ball,pow_one] using h
  have inc : ({x,1} : Finset G) ⊆ marking A := insert_subset hx (singleton_subset_iff.mpr (mark_unit A))
  simpa [ne] using card_le_card (inc.trans sub)

/-- The absolute statement has no small-radius exception. -/
theorem growth_squared (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤) (nv : ¬Group.IsVirtuallyNilpotent G)
    (big : 1 ≤ R) :
    (log R)^2 / 10^223 < log ((ball A R).card:ℝ) := by
  rcases le_or_gt 16 R with hi|lo
  · have p : (1:ℝ) ≤ (marking A).card := by
      exact_mod_cast (card_pos.mpr ⟨1,mark_unit A⟩ : 1 ≤ (marking A).card)
    have e := growth_squared_relative A top nv hi
    have d := (le_mul_of_one_le_right (exp_pos _).le p).trans_lt e
    exact (lt_log_iff_exp_lt ((exp_pos _).trans d)).mpr d
  have t : (2:ℝ) ≤ (ball A R).card := by exact_mod_cast size_at_least_two A top nv big
  have l := log_le_log (by norm_num : (0:ℝ) < 2) t
  have h : log R ≤ 16 := by linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le big)]
  linarith only [pow_le_pow_left₀ (log_nonneg big) h 2,l,
    one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

end BGT.Gap.Power
