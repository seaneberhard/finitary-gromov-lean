/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PowerGap.RealTrace

/-! An explicit power bound for each local factor in the divisor count. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

private theorem pow_step {x y u p : ℕ} (pos : 0 < u)
    (step : (u+1)^14 ≤ u^14*p) (lo : u ≤ x) (n : x^14 ≤ y) :
    (x+1)^14 ≤ y*p := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < u^14)
  calc
    _ = (u*(x+1))^14 := (mul_pow _ _ _).symm
    _ ≤ ((u+1)*x)^14 := Nat.pow_le_pow_left (by rw [mul_add,add_mul]; omega) _
    _ = (u+1)^14*x^14 := mul_pow _ _ _
    _ ≤ u^14*p*y := Nat.mul_le_mul step n
    _ = _ := by rw [mul_assoc,mul_comm p]

private theorem low_factor {p : ℕ} (hp : 2 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ 2^70*p^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    by_cases h : v+2 ≤ 32
    · exact (Nat.pow_le_pow_left h 14).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    rw [pow_succ p,← mul_assoc]
    exact pow_step (u := 32) (by decide)
      (le_trans (by decide : 33^14 ≤ (32:ℕ)^14*2) (Nat.mul_le_mul_left _ hp))
      (by omega) ih

private theorem mid_factor {p : ℕ} (hp : 512 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ 2^5*p^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rcases v with _|v
    · rw [pow_one]
      exact (le_refl ((2:ℕ)^14)).trans (Nat.mul_le_mul_left (2^5) hp)
    rw [pow_succ p,← mul_assoc]
    exact pow_step (u := 2) (by decide)
      (le_trans (by decide : 3^14 ≤ (2:ℕ)^14*512) (Nat.mul_le_mul_left _ hp))
      (by omega) ih

private theorem high_factor {p : ℕ} (hp : 16384 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ p^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ p]
    exact pow_step (u := 1) (by decide) (by simpa using hp) (by omega) ih

theorem divisor_factor {p : ℕ} (hp : 2 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ ((if p < 512 then 2^70 else 1) *
     (if p < 16384 then 2^5 else 1))*p^v := by
  split
  · split
    · exact (low_factor hp v).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide)))
    · omega
  · split
    · rw [one_mul]
      exact mid_factor (by omega) v
    · rw [one_mul,one_mul]
      exact high_factor (by omega) v

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
