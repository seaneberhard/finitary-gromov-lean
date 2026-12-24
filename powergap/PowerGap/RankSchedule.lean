/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Budgets
public import PowerGap.RankDepth

/-! A variable rank threshold. The fixed schedule supplies the tolerances for all blocks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace

set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}


def splitAt (e : ℕ) := if 3000001 < e then 2255700 else
  max 1510349 (min (e-2050) (min (max (1510899+(e-1512399)/2) (min (e-500000) (1511949+(e-1512399)/2))) 2255700))
def blockRank (e : ℕ) := max 1510349 (splitAt (e-1))
def splitSize (t d : ℕ) := splitAt (Nat.log t d)
def stageCount (t : ℕ) := t^744360

def reservedStages (t : ℕ) := stageCount t + 0

def outer (big : 6000001 ≤ t) :
    Schedule (t^3000001) (t^4512400) (t^2255641) (t^3021830) :=
  geometric (j := reservedStages t) (z := 2^(t^766830)) (D := 9/2)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (rank_power_room big (by decide))
    (by
      have a : stageCount t*t^2255641 = t^3000001 := by unfold stageCount; rw [← pow_add]
      exact a.ge.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    (rank_huge_ratio big _ (by decide)) (by norm_num)

theorem stageCount_range (big : 6000001 ≤ t) (hi : i < stageCount t) :
    0 ≤ (outer big).τ i ∧ (outer big).τ i ≤ 1/80000 := by
  have tp : 1 ≤ t := by omega
  have np : 1 ≤ t^3000001 := one_le_pow₀ tp
  have np' : 1 ≤ (↑(t^3000001:ℕ):ℝ) := by exact_mod_cast np
  refine ⟨by change 0 ≤ cut (reservedStages t) (2^(t^766830)) i; unfold cut; positivity,
    (cut_small np (rank_huge_ratio big 766830 (by decide)) (hi.trans_le (Nat.le_add_right _ _))).trans ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) np')

theorem splitSize_lo (t d : ℕ) : 1510349 ≤ splitSize t d := by
  unfold splitSize splitAt
  split <;> omega

theorem splitSize_hi (t d : ℕ) : splitSize t d ≤ 2255700 := by
  unfold splitSize splitAt
  split <;> omega

theorem splitAt_eq (e : ℕ) : splitAt e =
    max 1510349 (min (e-2050) (min (max (1510899+(e-1512399)/2) (min (e-500000) (1511949+(e-1512399)/2))) 2255700)) := by
  unfold splitAt
  split <;> omega

theorem splitAt_mono : Monotone splitAt := by
  intro i k h
  rw [splitAt_eq,splitAt_eq]
  refine max_le_max le_rfl (min_le_min (Nat.sub_le_sub_right h _) (min_le_min ?_ le_rfl))
  omega

theorem blockRank_steps : RankSteps blockRank := by
  intro j k jk
  unfold blockRank
  rw [splitAt_eq,splitAt_eq]
  apply lim_max (by omega)
  exact lim_max (by omega) (lim_min (by omega) (lim_min (lim_max (by omega) (lim_min (by omega) (by omega))) (by omega)))
where
  lim_min {a b c d i j : ℕ} (u : a+i ≤ c+j) (v : b+i ≤ d+j) : min a b+i ≤ min c d+j := by omega
  lim_max {a b c d i j : ℕ} (u : a+i ≤ c+j) (v : b+i ≤ d+j) : max a b+i ≤ max c d+j := by omega

theorem blockRank_base (e : ℕ) : 1510349 ≤ blockRank e := by
  unfold blockRank splitAt
  split <;> omega

theorem blockRank_budget {e : ℕ} (lo : 1875300 ≤ e) (hi : e ≤ 3000001) :
    blockRank e + 1 < e ∧ blockRank e + blockRank e + 1 ≤ e+1512397 := by
  unfold blockRank splitAt
  split <;> omega

theorem blockRank_agrees {e : ℕ} (_lo : 1875300 ≤ e) :
    blockRank e = splitAt (e-1) := by
  apply max_eq_right
  rw [splitAt_eq]
  omega

theorem split_room (big : 6000001 ≤ t) (dim : t^1512396 ≤ d) :
    splitSize t d + 2047 ≤ Nat.log t d := by
  have low := Nat.le_log_of_pow_le (by omega : 1 < t) dim
  rw [splitSize, splitAt_eq]
  exact cap _ _ low
where
  cap (e a : ℕ) (lo : 1512396 ≤ e) :
      max 1510349 (min (e-2050) a) + 2047 ≤ e := by omega

theorem split_power (big : 6000001 ≤ t) (dim : t^1512396 ≤ d) {k : ℕ}
    (fit : k ≤ splitSize t d + 2047) : t^k ≤ d := by
  have p := (pow_pos (by omega : 0 < t) _).trans_le dim
  exact (Nat.pow_le_pow_right (by omega : 0 < t) (fit.trans (split_room big dim))).trans
    (Nat.pow_log_le_self t p.ne')

theorem stage_total (big : 6000001 ≤ t) : reservedStages t + 2 ≤ t^744361 := by
  have p : 1 ≤ t := by omega
  have a : 1 ≤ t^744360 := one_le_pow₀ p
  exact le_trans (by unfold reservedStages stageCount; omega : reservedStages t+2 ≤ 4*t^744360)
    ((Nat.mul_le_mul_right _ (show 4 ≤ t by omega)).trans_eq (pow_succ' _ _).symm)

end BGT.Gap.Power.Rotations
