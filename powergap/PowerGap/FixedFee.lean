/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FixedCover

/-! A single square-dimensional refinement after the telescoping step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


theorem square_fee (big : 6000001 ≤ t) (rk : w ≤ t^(splitSize t d)) (rank : t^e ≤ d)
    (room : 2*(splitSize t d)+54 ≤ e+k) (low : 54 ≤ k) :
    squareFee t w d ≤ d*t^(k-1) := by
  have tp : 0 < t := by omega
  have a : t^52*w^2 ≤ d*t^(k-2) := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rk 2)).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_right _ rank)
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right tp (by omega)
  have b : d*t^52 ≤ d*t^(k-2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp (by omega))
  have v : squareFee t w d = 16*(t^52*w^2) + 4*(d*t^52) := by unfold squareFee; ring
  rw [v,show k-1=k-2+1 by omega,pow_succ' t (k-2),mul_left_comm d t]
  exact (show 16*(t^52*w^2)+4*(d*t^52) ≤ 20*(d*t^(k-2)) by omega).trans
    (Nat.mul_le_mul_right _ (by omega))

theorem square_step (big : 6000001 ≤ t) (rk : w ≤ t^(splitSize t d)) (rank : t^e ≤ d)
    (room : 2*(splitSize t d)+54 ≤ e+k) (low : 54 ≤ k) :
    2^(squareFee t w d) * 2^(d*t^(k-1)) ≤ 2^(d*t^k) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.add_le_add_right (square_fee big rk rank room low) _).trans
  rw [← two_mul,mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    ((pow_succ' t (k-1)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))))

end Sketch
end BGT.Gap.Power.Rotations
