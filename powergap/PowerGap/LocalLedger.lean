/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalError

/-! Combine all supplementary almost commuting records into one charge proportional to dimension. -/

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

theorem local_charge (big : 6000001 ≤ t) (d : ℕ) :
    (((2^(t^4*d))^(t^4) * 2^(t^4*d))^(t^4))^(t^2)*2^(t^4*d) ≤
    (2:ℕ)^(t^15*d) := by
  rw [← pow_mul,← pow_mul,← pow_add (2:ℕ),← pow_mul,← pow_add (2:ℕ)]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = (t^14+t^10+t^4)*d := by ring
    _ ≤ t^15*d := by
      apply Nat.mul_le_mul_right
      have a := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 10 ≤ 14)
      have b := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 4 ≤ 14)
      have c := Nat.mul_le_mul_right (t^14) (show 3 ≤ t by omega)
      rw [show t*t^14 = t^15 by ring] at c
      omega

theorem local_step (i : ℕ) : 4*(16^i+2) ≤ 16^(i+1) := by
  have := Nat.one_le_pow i 16 (by decide)
  rw [pow_succ]
  omega

theorem local_ceil (big : 6000001 ≤ t) (e : i ≤ t^2) : 16^i+2 ≤ 2^(t^7) :=
  (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 16) e) 2).trans (local_span big)

end Sketch
end BGT.Gap.Power.Rotations
