/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DoubleSchedule

/-! Matching the two error scales and transferring the original diameter inequality. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 1200000

variable {t i j d : ℕ}


theorem width_quarter {n r : ℕ} (np : 0 < n) (rp : 4 ≤ r) (space : i*r < n) :
    (i:ℝ)/(n:ℝ) ≤ 1/4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast (Nat.mul_le_mul_left _ rp).trans space.le

theorem outer_width (big : 600001 ≤ t) (space : i*t^220090 < t^300000) :
    15/40000 ≤ (outer big).ρ i := by
  have p : 1 ≤ t := by omega
  have z := width_quarter (pow_pos p _) ((by omega : 4 ≤ t).trans
    (le_self_pow₀ p (by decide))) space
  change 15/40000 ≤ widthAt (t^300000) 4 i
  unfold widthAt
  linarith only [z]

theorem inner_width (big : 600001 ≤ t) (space : i*t^203300 < t^250701) :
    7/20000 ≤ (innerSchedule big).ρ i := by
  have p : 1 ≤ t := by omega
  have z := width_quarter (pow_pos p _) ((by omega : 4 ≤ t).trans
    (le_self_pow₀ p (by decide))) space
  change 7/20000 ≤ widthAt (t^250701) (15/4) i
  unfold widthAt
  linarith only [z]

theorem inner_index (space : i*t^203300 < t^250701) : t^79910+i < stageCount t := by
  exact Nat.add_lt_add_left (index_bound (by rw [← pow_add]) space) _

theorem outer_index (space : i*t^220090 < t^300000) : i < t^79910 :=
  index_bound (by rw [← pow_add]) space

theorem shift_cut {z : ℝ} (p : 0 < z) (m n : ℕ) :
    cut (m+n) z (m+i) = cut n z i ∧ gap (m+n) z (m+i) = gap n z i := by
  unfold cut gap
  rw [add_assoc m i,add_assoc m n,pow_add z m (i+1),pow_add z m (n+2),pow_add z m i]
  constructor <;> field_simp

theorem inner_shift (big : 600001 ≤ t) (j : ℕ) :
    (outer big).τ (t^79910+j) = (innerSchedule big).τ j ∧
      (outer big).δ (t^79910+j) = (innerSchedule big).δ j :=
  shift_cut (i := j) (show (0:ℝ) < 2^(t^126240) by positivity) _ _

theorem outer_move (big : 600001 ≤ t) (space : i*t^220090 < t^300000) (j : ℕ) :
    (outer big).δ i ≤ (outer big).δ (t^79910+j) := by
  have le := outer_index space
  change gap _ _ _ ≤ gap _ _ _
  unfold gap
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)) (by norm_num)) (by positivity)

end BGT.Gap.Power.Rotations
