/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DrawCount

/-! A constant loss in log packing on each doubling, summed over at most t squared doublings. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000

theorem shell_factor (big : 6000001 ≤ t) {k : ℕ} (p : 1 ≤ k) :
    multiplicity (2^k) ≤ 2^(k*t^2) := by
  have e (j : ℕ) : 3*(100000000*2^k)^j ≤ 2^(2+(27+k)*j) := by
    rw [pow_add, pow_mul, pow_add]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) _)
  refine (e 16000001).trans (Nat.pow_le_pow_right (by decide) ?_)
  have a := Nat.mul_le_mul_left k (Nat.pow_le_pow_left big 2)
  exact le_trans (by norm_num; omega) a

theorem full_cost (big : 6000001 ≤ t) {k : ℕ} (p : 1 ≤ k) :
    2^k * multiplicity (2^k)^(t^2) ≤ 2^(k*t^5) := by
  refine (Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left (shell_factor big p) (t^2))).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have a : k ≤ k*t^4 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have b := Nat.mul_le_mul_left (k*t^4) (by omega : 2 ≤ t)
  rw [mul_assoc k (t^4) t,← pow_succ] at b
  have h : k*t^2*t^2 = k*t^4 := by ring
  rw [h]
  change k*t^4*2 ≤ k*t^5 at b
  omega

theorem pack_cost (big : 6000001 ≤ t) {d j k : ℕ} (d₀ : 0 < d) (l : j+5 ≤ k) :
    2^(d*t^j) * multiplicity (2^(d*t^j))^(t^2) ≤ 2^(d*t^k) := by
  have tp : 0 < t := by omega
  refine (full_cost big (by positivity : 0 < d*t^j)).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_assoc,← pow_add]
  exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right tp l)

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
