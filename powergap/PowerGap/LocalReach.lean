/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalNumbers

/-! Bound all word lengths needed in the descent by a single small power of the probe length bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}

theorem local_span (big : 6000001 ≤ t) :
    16^(t^2)+2 ≤ 2^(t^7) := by
  have u := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1 ≤ 5)
  rw [pow_one] at u
  have e : 5*t^2 ≤ t^7 := (Nat.mul_le_mul_right (t^2) (show 5 ≤ t^5 by omega)).trans_eq
    (by rw [← pow_add])
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4*t^2+1 ≤ t^7 by
    have := Nat.one_le_pow 2 t (by omega)
    omega)
  rw [pow_succ,pow_mul] at h
  have g : 2 ≤ 16^(t^2) := (by decide : 2 ≤ 16).trans
    (Nat.le_self_pow (by positivity : t^2 ≠ 0) 16)
  change 16^(t^2) * 2 ≤ 2^(t^7) at h
  omega

theorem local_reach (big : 6000001 ≤ t) (x : r ≤ 2^(t^7)) (y : p ≤ 2^(t^7)) :
    8*r+2 ≤ 2^(t^8) ∧ 25*(r*(p*p))+8*r ≤ 2^(t^8) := by
  have u : 4*t^7 ≤ t^8 :=
    (Nat.mul_le_mul_right (t^7) (show 4 ≤ t by omega)).trans_eq (by ring)
  have g := Nat.pow_le_pow_right (by decide : 0 < 2) u
  rw [mul_comm,pow_mul] at g
  set b := 2^(t^7)
  have a : 64 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 2) (by
    have := Nat.le_self_pow (by decide : (7:ℕ) ≠ 0) t
    omega : 6 ≤ t^7)
  have k := Nat.mul_le_mul x (Nat.mul_le_mul y y)
  have l : b ≤ b*(b*b) := Nat.le_mul_of_pos_right b (by positivity)
  have c := Nat.mul_le_mul_right (b*(b*b)) a
  rw [show b*(b*(b*b)) = b^4 by ring] at c
  constructor <;> omega

end Sketch
end BGT.Gap.Power.Rotations
