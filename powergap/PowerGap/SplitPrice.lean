/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Budget

/-! An extra admissible loss is proportional to the actual rank of the block. Keep the uniform allowance as well. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {n h r w d a b : ℕ}

def splitPrice (n h r w d : ℕ) := max w (r*d*h/(2*n^2))

theorem split_base : w ≤ splitPrice n h r w d := le_max_left _ _

theorem split_saving (np : 0 < n) (dim : h ≤ 32*n*(a+b))
    (wide : r ≤ a) (tall : r ≤ b) (room : 64*n^3*w ≤ r*h^2) :
    (2^splitPrice n h r w (a+b))^(2*n^2) ≤ (2:ℕ)^(2*(a*b)*h) := by
  unfold splitPrice
  rcases le_total (r*(a+b)*h/(2*n^2)) w with m|m
  · rw [max_eq_left m]
    exact enough_loss np dim wide tall room
  rw [max_eq_right m,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have p : r*(a+b) ≤ 2*(a*b) := by
    rw [mul_add,two_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul_right _ tall).trans_eq (mul_comm _ _))
      (Nat.mul_le_mul_right _ wide)
  exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_right _ p)

set_option exponentiation.threshold 3300000

variable {t m k : ℕ}

theorem linear_cost (big : 600001 ≤ t) (count : m ≤ t^257500) (rank : t^293998 ≤ k) :
    (t^18325+3)*(m*k)+t^569857 ≤ k*t^275860 := by
  have tp : 0 < t := by omega
  have a : t^18325+3 ≤ t^18326 := by
    rw [pow_succ' t 18325]
    have v : 1 ≤ t^18325 := one_le_pow₀ (by omega)
    have w := Nat.mul_le_mul_right (t^18325) (by omega : 4 ≤ t)
    omega
  have w : (t^18325+3)*(m*k) ≤ k*t^275859 := by
    rw [mul_comm m, mul_left_comm]
    refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul a count).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  have x : t^569857 ≤ k*t^275859 := by
    rw [show (569857:ℕ) = 293998+275859 by decide,pow_add]
    exact Nat.mul_le_mul_right _ rank
  rw [pow_succ' t 275859,mul_left_comm k t]
  exact (Nat.add_le_add w x).trans ((two_mul _).symm.le.trans
    (Nat.mul_le_mul_right _ (by omega)))

theorem linear_fit (big : 600001 ≤ t) (w k : ℕ) :
    k*t^275860 ≤ splitPrice (t^300000) (t^593999) (t^281868) w k := by
  refine le_trans ?_ (le_max_right _ _)
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have p : 0 < t := by omega
  rw [mul_comm (t^281868) k, mul_assoc k, mul_assoc k]
  apply Nat.mul_le_mul_left
  rw [mul_left_comm,← pow_mul,← pow_add,← pow_add]
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right p (by decide)

end BGT.Gap.Power.Rotations
