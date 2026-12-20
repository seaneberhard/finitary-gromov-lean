/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Budgets

/-! Two consecutive ranges of cuts. The second range is needed only after the dimension has dropped. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 1200000

variable {t i j d : ℕ}


def splitAt (e : ℕ) := if 250700 ≤ e then 220090 else 203300
def splitSize (t d : ℕ) := splitAt (Nat.log t d)
def stageCount (t : ℕ) := t^79910 + t^47401

def outer (big : 600001 ≤ t) :
    Schedule (t^300000) (t^506400) (t^220090) (t^409520) :=
  geometric (j := stageCount t) (z := 2^(t^126240)) (D := 4)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (by have : 0 < t := by omega
        positivity)
    (power_room big (by decide))
    (by unfold stageCount;rw [add_mul,← pow_add];exact Nat.le_add_right _ _)
    (huge_ratio big _ (by decide)) (by norm_num)

def innerSchedule (big : 600001 ≤ t) :
    Schedule (t^250701) (t^457100) (t^203300) (t^409520) :=
  have tp : 0 < t := by omega
  geometric (j := t^47401) (z := 2^(t^126240)) (D := 15/4)
    (by positivity) (by positivity) (by positivity)
    (by
      refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 2 ≤ t by omega))) ?_
      rw [← pow_succ',← pow_add,← pow_add]
      exact Nat.pow_le_pow_right tp (by decide))
    (by rw [← pow_add])
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.pow_le_pow_right tp
      (by decide : 250701 ≤ 300000))) (by norm_num : (0:ℝ) ≤ 80000)).trans
        (huge_ratio big _ (by decide))) (by norm_num)

theorem stageCount_range (big : 600001 ≤ t) (hi : i < stageCount t) :
    0 ≤ (outer big).τ i ∧ (outer big).τ i ≤ 1/80000 := by
  have tp : 1 ≤ t := by omega
  have np : 1 ≤ t^300000 := one_le_pow₀ tp
  have np' : 1 ≤ (↑(t^300000:ℕ):ℝ) := by exact_mod_cast np
  refine ⟨by change 0 ≤ cut (stageCount t) (2^(t^126240)) i; unfold cut; positivity,
    (cut_small np (huge_ratio big 126240 (by decide)) hi).trans ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) np')

theorem splitSize_lo (t d : ℕ) : 203300 ≤ splitSize t d := by
  unfold splitSize splitAt
  split <;> decide

theorem splitSize_hi (t d : ℕ) : splitSize t d ≤ 220090 := by
  unfold splitSize splitAt
  split <;> decide

theorem splitSize_large (big : 600001 ≤ t) (lo : t^250700 ≤ d) :
    splitSize t d = 220090 := by
  rw [splitSize,splitAt,ite_eq_left (Nat.le_log_of_pow_le (by omega) lo)]

theorem split_room (big : 600001 ≤ t) (dim : t^206397 ≤ d) :
    splitSize t d + 3097 ≤ Nat.log t d := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) dim
  unfold splitSize splitAt
  split <;> omega

theorem split_power (big : 600001 ≤ t) (dim : t^206397 ≤ d) {k : ℕ}
    (fit : k ≤ splitSize t d + 3097) : t^k ≤ d := by
  have p := (pow_pos (by omega : 0 < t) _).trans_le dim
  exact (Nat.pow_le_pow_right (by omega : 0 < t) (fit.trans (split_room big dim))).trans
    (Nat.pow_log_le_self t p.ne')

theorem stage_total (big : 600001 ≤ t) : stageCount t + 2 ≤ t^79911 := by
  have p : 1 ≤ t := by omega
  have h : t^47401 ≤ t^79910 := Nat.pow_le_pow_right p (by decide)
  have a : 1 ≤ t^79910 := one_le_pow₀ p
  exact le_trans (by unfold stageCount; omega : stageCount t+2 ≤ 4*t^79910)
    ((Nat.mul_le_mul_right _ (show 4 ≤ t by omega)).trans_eq (pow_succ' _ _).symm)

end BGT.Gap.Power.Rotations
