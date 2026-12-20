/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FilterCode
public import PowerGap.WedgeBudget

/-! Absorb the auxiliary polynomial dimension into one spare power in the spherical code estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t d e n j i k m l r M L H a : ℕ}

theorem coordinate_price_bound (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    d^2+1 ≤ 2^(t^2) := by
  have a : d^2 ≤ t^6000002 :=
    (Nat.pow_le_pow_left dim 2).trans_eq (pow_mul t 3000001 2).symm
  have p : 0 < t^6000002 := pow_pos (by omega) _
  calc
    _ ≤ 2*t^6000002 := by omega
    _ ≤ t*t^6000002 := Nat.mul_le_mul_right _ (by omega)
    _ = t^6000003 := (pow_succ' _ _).symm
    _ ≤ (2^(t-2))^6000003 := by
      apply Nat.pow_le_pow_left
      rw [show t-2=t-3+1 by omega,pow_succ']
      have := Nat.lt_two_pow_self (n := t-3)
      omega
    _ ≤ 2^(t^2) := by
      rw [← pow_mul,sq]
      apply Nat.pow_le_pow_right (by decide)
      refine (Nat.mul_le_mul_left (t-2) (show 6000003 ≤ t+2 by omega)).trans ?_
      have ht : t-2+2=t := by omega
      nlinarith

theorem sieve_price_bound (big : 6000001 ≤ t) (dim : d ≤ t^3000001)
    (deg : M ≤ d*t^m) (room : 2+m ≤ j) :
    (d^2+1)^M ≤ 2^(d*t^j) := by
  refine (Nat.pow_le_pow_left (coordinate_price_bound big dim) _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ deg).trans ?_
  rw [mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) room)

theorem filter_discount (big : 6000001 ≤ t) {N : ℕ} (cost : N ≤ 2^k) (i : ℕ) :
    (N:ℝ)*invPower t (i+1)^(2*k) ≤ invPower t i^(2*k) := by
  have h : N ≤ (t^1)^(2*k) := by
    rw [pow_mul]
    exact cost.trans (Nat.pow_le_pow_left (by
      rw [pow_one]; exact (show 2 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)) _)
  have g : (N:ℝ) ≤ power t 1^(2*k) := by unfold power; exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right g
    (pow_nonneg (invPower_pos big _).le _)).trans_eq ?_
  rw [← mul_pow,← invPower_mul,mul_left_comm,show invPower t 1 = (power t 1)⁻¹ from rfl,
    mul_inv_cancel₀ (power_pos big _).ne',mul_one]

theorem filter_small (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^3000001)
    (size : e ≤ d*t^l) (deg : M ≤ d*t^m) (room : 2+m ≤ j) (cap : j ≤ l)
    (angle : l < j+(i+i)) :
    2*(filterRank d e (d*t^j) M:ℝ)*(invPower t (i+1)^(d*t^j))^2 ≤ 1 := by
  have tp : 0 < t := by omega
  have cheap : 8*((e+d*t^j-1:ℕ):ℝ)*invPower t i^2 ≤ ((d*t^j:ℕ):ℝ) := by
    rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _)]
    have a : 8*(e+d*t^j-1) ≤ (d*t^j)*t^(i+i) := by
      rw [mul_assoc,← pow_add]
      refine le_trans (b := 16*(d*t^l)) ?_ ?_
      · have := Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp cap)
        omega
      rw [mul_left_comm]
      refine Nat.mul_le_mul_left _ ?_
      apply (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)).trans
      rw [← pow_succ']
      exact Nat.pow_le_pow_right tp angle
    unfold power
    exact_mod_cast a
  have two := ((by omega : 2 ≤ t).trans (Nat.le_self_pow (by omega : j ≠ 0) t)).trans
    (Nat.le_mul_of_pos_left _ dp)
  refine le_trans ?_ (small_binomial _ _ two cheap)
  rw [filterRank,Nat.cast_mul,← mul_assoc,mul_assoc (2*_:ℝ),← pow_mul,mul_comm (d*t^j) 2]
  have p := invPower_pos big (i+1)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (filter_discount big (sieve_price_bound big dim deg room) i) (by positivity) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
