/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalExponent
public import PowerGap.LocalReach

/-! Control the accumulated error of the commutator expansions. -/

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

theorem local_accumulate (big : 6000001 ≤ t) (dim : n ≤ (2^t)^13900000)
    (x : r ≤ 2^(t^7)) (y : p ≤ 2^(t^7)) :
    10*r*p^6*n^2591 ≤ 2^(t^8) := by
  have z := local_power_size big dim (by decide : 2591 ≤ 6130)
  have a : 10 ≤ 2^(t^7) := (by decide : 10 ≤ 2^4).trans
    (Nat.pow_le_pow_right (by decide) (by
      have := Nat.le_self_pow (by decide : (7:ℕ) ≠ 0) t
      omega : 4 ≤ t^7))
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a x) (Nat.pow_le_pow_left y 6))
    (z.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 3 ≤ 7))))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = 9*t^7 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right (t^7) (show 9 ≤ t by omega)).trans_eq (by ring)

theorem local_meta_small (big : 6000001 ≤ t) (large : 6000001 ≤ n)
    (dim : n ≤ (2^t)^13900000) (x : r ≤ 2^(t^7)) (y : p ≤ 2^(t^7))
    (q : η ≤ ((2:ℝ)^(t^8))⁻¹) : metaErr r (p*p) η ≤ invPower n 2591 := by
  have u : metaErr r (p*p) η = ((10*r*p^6:ℕ):ℝ)*η := by
    unfold metaErr
    push_cast
    ring
  rw [u]
  refine (mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ ↑(10*r*p^6:ℕ))).trans ?_
  rw [← div_eq_mul_inv,invPower,← one_div,div_le_div_iff₀ (by positivity) (power_pos large _),
    one_mul]
  unfold power
  exact_mod_cast local_accumulate big dim x y

end Sketch
end BGT.Gap.Power.Rotations
