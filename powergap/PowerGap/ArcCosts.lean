/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SieveDecay

/-! The two tests fit the available polynomial degree and scalar covering budgets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t d e n j i k m l r M L H a : ℕ}

theorem sieve_degree_budget (big : 600001 ≤ t) {q N : ℕ}
    (a : q ≤ t^i) (b : N ≤ t^i) (room : 162151+i+i ≤ m) (d : ℕ) :
    q*d*(2*t^162150)*N ≤ d*t^m := by
  have tp : 0 < t := by omega
  rw [mul_comm q, mul_assoc d, mul_assoc d]
  apply Nat.mul_le_mul_left
  have r : 2*t^162150 ≤ t^162151 := by
    rw [pow_succ' t 162150]
    exact Nat.mul_le_mul_right _ (by omega)
  refine (Nat.mul_le_mul (Nat.mul_le_mul a r) b).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right tp (by omega)

theorem arc_price (big : 600001 ≤ t) (dp : 0 < d) :
    t^22986*2+2*t^22986*(t^162150*d) ≤ d*t^185137 := by
  have tp : 0 < t := by omega
  have u : t^22986 ≤ d*t^185136 := (Nat.pow_le_pow_right tp (by decide : 22986 ≤ 185136)).trans
    (Nat.le_mul_of_pos_left _ dp)
  have a : 2*t^22986*(t^162150*d) = 2*(d*t^185136) := by
    rw [show 185136 = 22986+162150 by decide,pow_add]
    ring
  rw [a,pow_succ' t 185136,mul_left_comm d]
  exact (show t^22986*2+2*(d*t^185136) ≤ 4*(d*t^185136) by omega).trans
    (Nat.mul_le_mul_right _ (by omega))

theorem arc_total (big : 600001 ≤ t) (dp : 0 < d) (room : 185137 ≤ j+4) :
    2^(d*t^(j+4))*2^(t^22986*2+2*t^22986*(t^162150*d)) ≤ 2^(d*t^(j+5)) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := (arc_price big dp).trans (Nat.mul_le_mul_left d
    (Nat.pow_le_pow_right (by omega : 0 < t) room))
  rw [show j+5 = j+4+1 by omega,pow_succ' t (j+4),mul_left_comm d t]
  exact (show _ ≤ 2*(d*t^(j+4)) from (Nat.add_le_add le_rfl h).trans_eq
    (two_mul _).symm).trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ t))

end Sketch
end BGT.Gap.Power.Rotations
