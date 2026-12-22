/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandParameters
public import PowerGap.LocalFitUnits

/-! Conversion between exponential precision and polynomial separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


def termE (u i : ℕ) := (tower u i)⁻¹

theorem termE_pos (u i : ℕ) : 0 < termE u i := inv_pos.mpr (tower_pos _ _)
theorem termE_mono (big : 6000001 ≤ u) (h : i ≤ j) : termE u j ≤ termE u i :=
  inv_anti₀ (tower_pos _ _) (tower_mono big h)

theorem termE_gain (big : 6000001 ≤ u) (lt : i < j) (high : 2 < j) :
    100*termE u j ≤ termE u i :=
  tower_fraction big high lt (tower_up big _ le_rfl (by norm_num))

theorem termE_power (big : 6000001 ≤ u) (max : k ≤ 120000000) (l : 4 ≤ i) :
    100*termE u i ≤ invPower u k := by
  have room : k ≤ u^2 :=
    max.trans ((by decide : 120000000 ≤ (6000001:ℕ)^2).trans (Nat.pow_le_pow_left big 2))
  have b : (u^k : ℕ) ≤ (2:ℕ)^(u^3) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := u)).le k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ room).trans
      (pow_succ' u 2).symm.le)
  have m : power u k ≤ tower u 3 := by unfold power tower;exact_mod_cast b
  refine (termE_gain big (by omega : 3 < i) (by omega)).trans ?_
  exact inv_anti₀ (power_pos big _) m

theorem terminal_inter (big : 6000001 ≤ u) (hi : 4 ≤ i) (le : i < j)
    (k : ℕ) (max : k ≤ 25000000) :
    100*power u k*termE u j ≤ termE u i :=
  Summand.pay big max (by norm_num) (by omega) le

theorem terminal_metric (u k : ℕ) : invPower (u^k) 5 = invPower u (k*5) := by
  rw [invPower,invPower,power,power,pow_mul]

theorem terminal_count (big : 6000001 ≤ u) (h : d ≤ u^3000001) :
    2*(d:ℝ)*wordEps (u^806442) ≤ invPower (u^18000000) 5 := by
  rw [terminal_metric]
  change 2*(d:ℝ)*termE u 806442 ≤ invPower u 90000000
  have w : (d:ℝ) ≤ power u 3000001 := Nat.cast_le.mpr h
  have v := terminal_inter big (by decide : 4 ≤ 10) (by decide : 10 < 806442)
    3000001 (by decide)
  have z := termE_power big (by decide : 90000000 ≤ 120000000) (by decide : 4 ≤ 10)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num : (2:ℝ) ≤ 100) w (by positivity) (by norm_num))
    (termE_pos _ _).le) ?_
  linarith only [v,z,termE_pos u 10]

end Sketch
end BGT.Gap.Power.Rotations
