/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankLines
public import PowerGap.StableCover
public import PowerGap.WalshCost

/-! Charge a square for the action on the almost invariant exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

variable {t i h d r m : ℕ}

theorem stable_square (big : 6000001 ≤ t) (dim : t^1549996 ≤ d) (rank : r ≤ 4*t^(splitSize t d)) :
    r^2 ≤ d*t^1549939 := by
  have tp : 0 < t := by omega
  have pos := (pow_pos tp _).trans_le dim
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) dim
  have p := (Nat.mul_le_mul_right (t^(splitSize t d)) (by omega : 4 ≤ t)).trans_eq
    (pow_succ' t (splitSize t d)).symm
  refine (Nat.pow_le_pow_left (rank.trans p) 2).trans ?_
  rw [← pow_mul]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_log_le_self t pos.ne'))
  rw [← pow_add]
  refine Nat.pow_le_pow_right tp ?_
  have split_bound := (rank_lines h).2
  omega

theorem stable_charge (big : 6000001 ≤ t) (samples : m ≤ t^1549939)
    (size : r^2 ≤ d*t^1549939) :
    (t^10+3)*r^2+(t^9+3)*(m*d) ≤ d*t^1549968 := by
  have tp : 0 < t := by omega
  have p : t^10+3 ≤ t^11 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  have q : t^9+3 ≤ t^11 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  rw [mul_comm m d]
  refine (Nat.add_le_add (Nat.mul_le_mul p size)
    (Nat.mul_le_mul q (Nat.mul_le_mul_left _ samples))).trans ?_
  rw [mul_left_comm,← mul_add,← pow_add]
  exact Nat.mul_le_mul_left _ (power_add (by omega) (by decide) (by decide))

end Sketch
end BGT.Gap.Power.Rotations
