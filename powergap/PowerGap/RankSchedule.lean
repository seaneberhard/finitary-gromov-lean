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

set_option exponentiation.threshold 4800000

variable {t i j d : ℕ}


def splitAt (e : ℕ) := if 1200000 < e then 932833 else
  max 798900 (min (e-2600) (800000+(e-801500)/3))
def blockRank (e : ℕ) := splitAt (e-1)
def splitSize (t d : ℕ) := splitAt (Nat.log t d)
def stageCount (t : ℕ) := t^267200

def outer (big : 2400001 ≤ t) :
    Schedule (t^1200000) (t^2001500) (t^932800) (t^1600350) :=
  geometric (j := stageCount t) (z := 2^(t^533540)) (D := 4)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (rank_power_room big (by decide))
    (by unfold stageCount;rw [← pow_add])
    (rank_huge_ratio big _ (by decide)) (by norm_num)

theorem stageCount_range (big : 2400001 ≤ t) (hi : i < stageCount t) :
    0 ≤ (outer big).τ i ∧ (outer big).τ i ≤ 1/80000 := by
  have tp : 1 ≤ t := by omega
  have np : 1 ≤ t^1200000 := one_le_pow₀ tp
  have np' : 1 ≤ (↑(t^1200000:ℕ):ℝ) := by exact_mod_cast np
  refine ⟨by change 0 ≤ cut (stageCount t) (2^(t^533540)) i; unfold cut; positivity,
    (cut_small np (rank_huge_ratio big 533540 (by decide)) hi).trans ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) np')

theorem splitSize_lo (t d : ℕ) : 798900 ≤ splitSize t d := by
  unfold splitSize splitAt
  split <;> omega

theorem splitSize_hi (t d : ℕ) : splitSize t d ≤ 932833 := by
  unfold splitSize splitAt
  split <;> omega

theorem splitAt_mono : Monotone splitAt := by
  intro i k h
  unfold splitAt
  split_ifs <;> omega

theorem blockRank_steps : RankSteps blockRank := by
  intro j k jk
  unfold blockRank splitAt
  split_ifs <;> omega

theorem blockRank_base (e : ℕ) : 798900 ≤ blockRank e := by
  unfold blockRank splitAt
  split <;> omega

theorem blockRank_budget {e : ℕ} (lo : 801498 ≤ e) (hi : e ≤ 1200000) :
    blockRank e + 1 < e ∧ blockRank e + blockRank e + 1 ≤ e+801498 := by
  unfold blockRank splitAt
  split <;> omega

theorem split_room (big : 2400001 ≤ t) (dim : t^801497 ≤ d) :
    splitSize t d + 2047 ≤ Nat.log t d := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) dim
  unfold splitSize splitAt
  split <;> omega

theorem split_power (big : 2400001 ≤ t) (dim : t^801497 ≤ d) {k : ℕ}
    (fit : k ≤ splitSize t d + 2047) : t^k ≤ d := by
  have p := (pow_pos (by omega : 0 < t) _).trans_le dim
  exact (Nat.pow_le_pow_right (by omega : 0 < t) (fit.trans (split_room big dim))).trans
    (Nat.pow_log_le_self t p.ne')

theorem stage_total (big : 2400001 ≤ t) : stageCount t + 2 ≤ t^267201 := by
  have p : 1 ≤ t := by omega
  have a : 1 ≤ t^267200 := one_le_pow₀ p
  exact le_trans (by unfold stageCount; omega : stageCount t+2 ≤ 4*t^267200)
    ((Nat.mul_le_mul_right _ (show 4 ≤ t by omega)).trans_eq (pow_succ' _ _).symm)

end BGT.Gap.Power.Rotations
