/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermFront

/-! Pay once for every transfer and both initial column records. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


theorem front_le (big : 6000001 ≤ u) (grow : d*u^787840 ≤ w)
    (width : a^2 ≤ w) : frontPrice u a d ≤ u^42*w := by
  have up : 0 < u := by omega
  have dd := (Nat.le_mul_of_pos_right d (pow_pos up 787840)).trans grow
  have g := Nat.le_self_pow (by decide : (40:ℕ) ≠ 0) u
  have h := Nat.le_self_pow (by decide : (787840:ℕ) ≠ 0) u
  have p : (u^40+3)*(d+a^2) ≤ (2*u^40)*(2*w) := Nat.mul_le_mul (by omega) (by omega)
  have q : (u^787840+3)*d ≤ 2*w := by
    refine (Nat.mul_le_mul_right _ (show u^787840+3 ≤ 2*u^787840 by omega)).trans ?_
    rw [Nat.mul_assoc,Nat.mul_comm (u^787840)]
    exact Nat.mul_le_mul_left _ grow
  have m := Nat.mul_le_mul_right w (Summand.step big
    (by decide : 40 < 42) (by decide : 6 ≤ 6000001))
  have f := Nat.le_mul_of_pos_left w (pow_pos up 40)
  unfold frontPrice
  rw [show (2*u^40)*(2*w)=4*(u^40*w) by ring] at p
  rw [Nat.mul_assoc] at m
  omega

theorem terminal_cost (big : 6000001 ≤ t) (lo : t^14800000 ≤ u)
    (grow : d*u^787840 ≤ w) (width : a^2 ≤ w)
    (first : l ≤ 2^(frontPrice u a d)*i)
    (second : i ≤ j^(t^4)*2^(t^16*d))
    (last : j < 2^(u^3*(u^3*w))) : l ≤ 2^(u^43*w) := by
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  have up : 0 < u := by omega
  refine first.trans ((Nat.mul_le_mul_left _
    (second.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left last.le _)))).trans ?_)
  rw [← pow_mul,← pow_add,← pow_add]
  have tt := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 4 ≤ 14800000)).trans lo
  have a₀ := Nat.mul_le_mul_left (u^3*(u^3*w)) tt
  rw [show u^3*(u^3*w)*u=u^7*w by ring] at a₀
  have t₁ := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 16 ≤ 14800000)).trans lo
  have b₀ : t^16*d ≤ w := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (t₁.trans (Nat.le_self_pow (by decide) _))).trans grow
  have p := front_le b grow width
  have h := Nat.mul_le_mul_right w (Nat.pow_le_pow_right up (by decide : 7 ≤ 42))
  have g := Nat.le_mul_of_pos_left w (pow_pos up 42)
  have k := Nat.mul_le_mul_right w (Summand.step b
    (by decide : 42 < 43) (by decide : 3 ≤ 6000001))
  rw [Nat.mul_assoc] at k
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
