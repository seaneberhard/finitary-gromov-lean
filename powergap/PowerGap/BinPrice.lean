/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BinTuples
public import PowerGap.OrderEntropy

/-! A cubic power of the scale is enough per dimension for all the simultaneous tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {Q t h d : ℕ}

set_option exponentiation.threshold 25000000

theorem stamp_price (big : 6000001 ≤ t) (q : Q ≤ t^1100461) (lower : 3 ≤ h)
    (bd : Fintype.card B = d*2) :
    Fintype.card (Finset B × (B → Stamp Q)) ≤ 2^(d*t^h) := by
  have tp : 0 < t := by omega
  have a : 256*Q+1 ≤ t^1100462 := by
    have v : 0 < t^1100461 := by positivity
    rw [pow_succ' t 1100461]
    exact (show 256*Q+1 ≤ 257*t^1100461 by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have b : 2*Fintype.card (Stamp Q) ≤ 2^(t^2) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    refine (Nat.mul_le_mul (by omega : 2 ≤ t) (Nat.mul_le_mul a a)).trans ?_
    rw [← pow_add,← pow_succ']
    exact power_two big (by decide)
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,← mul_pow,bd]
  refine (Nat.pow_le_pow_left b _).trans ?_
  rw [← pow_mul,mul_comm (t^2),mul_assoc]
  refine Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_)
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right tp lower

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
