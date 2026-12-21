/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalBudget

/-! Add the cost of refining every coarse cell to the last test precision. -/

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

theorem final_cost (big : 6000001 ≤ t) (large : 6000001 ≤ n) (hi : n ≤ (2^t)^13900000)
    (sm : η ≤ ((2:ℝ)^(t^8))⁻¹) :
    η ≤ invPower n (4*120+31) ∧ n^(120+3) ≤ 2^(t^4) := by
  constructor
  · refine sm.trans ?_
    rw [invPower,inv_le_inv₀ (by positivity) (power_pos large _)]
    unfold power
    exact_mod_cast (local_power_size big hi (by decide : 4*120+31 ≤ 6130)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
        (by decide : 3 ≤ 8)))
  exact (local_power_size big hi (by decide : 120+3 ≤ 6130)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 3 ≤ 4)))

theorem final_sum (big : 6000001 ≤ t) (d m : ℕ) :
    (m*2^(t^4*d))^(t^4)*2^(t^15*d) ≤ m^(t^4)*2^(t^16*d) := by
  rw [mul_pow,mul_assoc,← pow_mul,← pow_add (2:ℕ)]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rw [show t^4*d*t^4+t^15*d = (t^8+t^15)*d by ring]
  apply Nat.mul_le_mul_right
  have a := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 8 ≤ 15)
  have u := Nat.mul_le_mul_right (t^15) (show 2 ≤ t by omega)
  rw [show t*t^15 = t^16 by ring] at u
  omega

end Sketch
end BGT.Gap.Power.Rotations
