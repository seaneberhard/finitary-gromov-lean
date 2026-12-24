/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalFitCount

/-! All alphabet changes and all products used to mark summands fit in one window of words. -/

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

set_option exponentiation.threshold 50000000
variable {t i b : ℕ}
set_option exponentiation.threshold 50000000
variable {v u d B L R A : ℕ}

theorem local_word_price (big : 6000001 ≤ t) (high : t^12 ≤ A) :
    wordRate t^1485003 ≤ 2^A := by
  unfold wordRate
  rw [← pow_succ',← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have a : t^8+1 ≤ t^9 := by
    have b := Nat.mul_le_mul_left (t^8) (show 2 ≤ t by omega)
    have p := Nat.one_le_pow 8 t (by omega)
    rw [← pow_succ,show 8+1 = (9:ℕ) by rfl] at b
    omega
  refine (Nat.mul_le_mul a (by omega : 1485003 ≤ t)).trans ?_
  rw [← pow_succ]
  exact (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 9+1 ≤ 12)).trans high

theorem local_word_count (big : 6000001 ≤ t) (high : t^12 ≤ A)
    (small : n ≤ (2^t)^14900000) :
    2*n ≤ 2^A := by
  have a := local_power_size big small (by decide : 1 ≤ 6130)
  rw [pow_one] at a
  refine (Nat.mul_le_mul_left 2 a).trans ?_
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 3 < 12)).trans_le high

theorem local_windows (big : 6000001 ≤ t) (high : t^12 ≤ A)
    (small : n ≤ (2^t)^14900000) (d : m ≤ n) (cost : p ≤ 2^A) (cap : 120000000*A ≤ L) :
    (2^(3*A))^40000000 ≤ 2^L ∧ wordRate t^1485003*p*m ≤ 2^(3*A) ∧
      2*wordRate t^1485003 ≤ 2^(3*A) := by
  have a := local_word_price big high
  have g := local_word_count big high small
  constructor
  · rw [← pow_mul,show 3*A*40000000 = 120000000*A by ring]
    exact Nat.pow_le_pow_right (by decide) cap
  constructor
  · refine (Nat.mul_le_mul (Nat.mul_le_mul a cost) (show m ≤ 2^A by omega)).trans_eq ?_
    rw [← pow_add,← pow_add,show A+A+A = 3*A by omega]
  refine (Nat.mul_le_mul_left 2 a).trans ?_
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have x := Nat.one_le_pow 12 t (by omega)
  omega

end Sketch
end BGT.Gap.Power.Rotations
