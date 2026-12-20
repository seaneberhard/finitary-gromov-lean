/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StageCost

/-! A concrete choice of all three scalar tests within the tolerance between consecutive strong cuts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

set_option exponentiation.threshold 25000000

variable {t i n k j : ℕ}

def tower (t k : ℕ) := (2:ℝ)^(t^k)

theorem tower_one (t k : ℕ) : 1 ≤ tower t k :=
  one_le_pow₀ (by norm_num)

theorem tower_pos (t k : ℕ) : 0 < tower t k := zero_lt_one.trans_le (tower_one _ _)

theorem tower_raise (big : 6000001 ≤ t) {m : ℕ} (l : k < j) (small : m ≤ t) :
    (tower t k)^m ≤ tower t j := by
  have tp : 0 < t := by omega
  rw [tower,tower,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ small).trans
    ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right tp l)))

theorem tower_big (big : 6000001 ≤ t) (k : ℕ) (l : 2 ≤ k) : 80000 ≤ tower t k := by
  have tp : 1 ≤ t := by omega
  have pos : 1 ≤ (↑(t^3000001:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ tp)
  exact (le_mul_of_one_le_right (by norm_num) pos).trans (rank_huge_ratio big k l)

theorem weak_dim (big : 6000001 ≤ t) (dim : n ≤ t^300000) (k : ℕ) (l : 2 ≤ k) :
    (n:ℝ) ≤ tower t k := by
  exact (Nat.cast_le.mpr dim).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num)).trans (huge_ratio big k l))

theorem strong_dim (big : 6000001 ≤ t) (dim : n ≤ t^3000001) (k : ℕ) (l : 2 ≤ k) :
    (n:ℝ) ≤ tower t k := by
  exact (Nat.cast_le.mpr dim).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num)).trans (rank_huge_ratio big k l))


end BGT.Gap.Power.Rotations
