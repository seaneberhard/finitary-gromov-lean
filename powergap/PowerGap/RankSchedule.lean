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

set_option exponentiation.threshold 1500000

variable {t i j d : ℕ}


def splitAt (e : ℕ) := if 300001 < e then 228499 else
  max 192949 (min (e-2050) (193499+(e-194999)/3))
def blockRank (e : ℕ) := splitAt (e-1)
def splitSize (t d : ℕ) := splitAt (Nat.log t d)
def stageCount (t : ℕ) := t^71510

def outer (big : 600001 ≤ t) :
    Schedule (t^300001) (t^495000) (t^228491) (t^387768) :=
  geometric (j := stageCount t) (z := 2^(t^123450)) (D := 4)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (rank_power_room big (by decide))
    (by unfold stageCount;rw [← pow_add])
    (rank_huge_ratio big _ (by decide)) (by norm_num)

theorem stageCount_range (big : 600001 ≤ t) (hi : i < stageCount t) :
    0 ≤ (outer big).τ i ∧ (outer big).τ i ≤ 1/80000 := by
  have tp : 1 ≤ t := by omega
  have np : 1 ≤ t^300001 := one_le_pow₀ tp
  have np' : 1 ≤ (↑(t^300001:ℕ):ℝ) := by exact_mod_cast np
  refine ⟨by change 0 ≤ cut (stageCount t) (2^(t^123450)) i; unfold cut; positivity,
    (cut_small np (rank_huge_ratio big 123450 (by decide)) hi).trans ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) np')

theorem splitSize_lo (t d : ℕ) : 192949 ≤ splitSize t d := by
  unfold splitSize splitAt
  split <;> omega

theorem splitSize_hi (t d : ℕ) : splitSize t d ≤ 228499 := by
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

theorem blockRank_base (e : ℕ) : 192949 ≤ blockRank e := by
  unfold blockRank splitAt
  split <;> omega

theorem blockRank_budget {e : ℕ} (lo : 194997 ≤ e) (hi : e ≤ 300001) :
    blockRank e + 1 < e ∧ blockRank e + blockRank e + 1 ≤ e+194997 := by
  unfold blockRank splitAt
  split <;> omega

theorem split_room (big : 600001 ≤ t) (dim : t^194996 ≤ d) :
    splitSize t d + 2047 ≤ Nat.log t d := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) dim
  unfold splitSize splitAt
  split <;> omega

theorem split_power (big : 600001 ≤ t) (dim : t^194996 ≤ d) {k : ℕ}
    (fit : k ≤ splitSize t d + 2047) : t^k ≤ d := by
  have p := (pow_pos (by omega : 0 < t) _).trans_le dim
  exact (Nat.pow_le_pow_right (by omega : 0 < t) (fit.trans (split_room big dim))).trans
    (Nat.pow_log_le_self t p.ne')

theorem stage_total (big : 600001 ≤ t) : stageCount t + 2 ≤ t^71511 := by
  have p : 1 ≤ t := by omega
  have a : 1 ≤ t^71510 := one_le_pow₀ p
  exact le_trans (by unfold stageCount; omega : stageCount t+2 ≤ 4*t^71510)
    ((Nat.mul_le_mul_right _ (show 4 ≤ t by omega)).trans_eq (pow_succ' _ _).symm)

end BGT.Gap.Power.Rotations
