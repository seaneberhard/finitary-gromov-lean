/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CommutantCount

/-! Word lengths for a telescoping argument. The dependence on the design parameter q is linear even at the final step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t q i j h k n N l : ℕ}

def orbitLength (t q j : ℕ) := 2^(5*j+t^20200)*(q+1)

theorem orbit_succ (t q j : ℕ) :
    orbitLength t q (j+1) = 32*orbitLength t q j := by
  unfold orbitLength
  rw [show 5*(j+1)+t^20200 = 5+(5*j+t^20200) by omega,pow_add, mul_assoc]
  rfl

theorem orbit_floor (t q j : ℕ) : 2^(t^20200)*(q+1) ≤ orbitLength t q j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem orbit_poly (big : 600001 ≤ t) (q j : ℕ) (k : ℕ) (p : k ≤ 10000000) :
    t^k*(q+1) ≤ orbitLength t q j := by
  have a := polynomial_le_tower big p 20200 (by decide)
  unfold tower at a
  exact (Nat.mul_le_mul_right _ (by exact_mod_cast a : t^k ≤ (2:ℕ)^(t^20200))).trans
    (orbit_floor t q j)

theorem orbit_upper (big : 600001 ≤ t) (q : ℕ) (step : j ≤ t^57140) :
    orbitLength t q j ≤ 2^(t^57300)*(q+1) := by
  have p : 0 < t := by omega
  have u : 5*j ≤ t^57141 := by
    rw [pow_succ' t 57140]
    exact Nat.mul_le_mul (by omega) step
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)
  exact (Nat.add_le_add_right u _).trans (power_add (by omega) (by decide) (by decide))

theorem orbit_limit (big : 600001 ≤ t) (len : q ≤ 2^(t^235300)) (step : j ≤ t^57140) :
    2*orbitLength t q j ≤ 2^(t^260000) := by
  have p : 1 ≤ (2:ℕ)^(t^235300) := one_le_pow₀ (by decide)
  have a : q+1 ≤ 2*2^(t^235300) := by omega
  refine (Nat.mul_le_mul_left 2 (orbit_upper big q step)).trans ?_
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ a)).trans ?_
  rw [← pow_succ',← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have g := power_add (by omega : 2 ≤ t) (by decide : 57300 < 235301)
    (by decide : 235300 < 235301)
  have f : t^235301 + 2 ≤ t^260000 := by
    refine (Nat.add_le_add_left (by omega : 2 ≤ t) _).trans ?_
    simpa only [pow_one] using power_add (by omega : 2 ≤ t)
      (by decide : 235301 < 260000) (by decide : 1 < 260000)
  omega

end Sketch
end BGT.Gap.Power.Rotations
