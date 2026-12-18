/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCode

/-! A polynomial divided difference of the Chebyshev recurrence, including equal arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {k n : ℕ} {x y : ℝ}

def turnCos : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n+2, x => 2*x*turnCos (n+1) x - turnCos n x

def turnSlope : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 1
  | n+2, x, y => 2*x*turnSlope (n+1) x y - turnSlope n x y + 2*turnCos (n+1) y

theorem turnSlope_eq (n : ℕ) (x y : ℝ) :
    (x-y)*turnSlope n x y = turnCos n x-turnCos n y := by
  induction n using Nat.twoStepInduction with
  | zero => simp [turnSlope,turnCos]
  | one => simp [turnSlope,turnCos]
  | more n u v =>
    rw [turnSlope,turnCos,turnCos]
    linear_combination 2*x*v-u

theorem turnCos_one (n : ℕ) : turnCos n 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n u v => rw [turnCos,u,v]; norm_num

theorem turnSlope_one (n : ℕ) : turnSlope n 1 1 = (n:ℝ)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [turnSlope]
  | one => simp [turnSlope]
  | more n u v =>
    rw [turnSlope,u,v,turnCos_one]
    push_cast
    ring

theorem turnCos_energy (n : ℕ) (x : ℝ) :
    (turnCos (n+1) x-x*turnCos n x)^2 + (1-x^2)*(turnCos n x)^2 = 1-x^2 := by
  induction n with
  | zero => simp [turnCos]
  | succ n ih =>
    rw [turnCos]
    linear_combination ih

theorem turnCos_le (n : ℕ) (a : |x| ≤ 1) : |turnCos n x| ≤ 1 := by
  have b : x^2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have e := turnCos_energy n x
  rcases b.eq_or_lt with h|h
  · clear e
    induction n with
    | zero => simp [turnCos]
    | succ n ih =>
      have q := turnCos_energy n x
      rw [h,sub_self,zero_mul,add_zero,sq_eq_zero_iff,sub_eq_zero] at q
      rw [q,abs_mul]
      exact (mul_le_mul_of_nonneg_left ih (abs_nonneg x)).trans (by simpa using a)
  · have z : (turnCos n x)^2 ≤ 1 :=
      le_of_mul_le_mul_left (by nlinarith only [e,sq_nonneg (turnCos (n+1) x-x*turnCos n x)]) (sub_pos.mpr h)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end Sketch
end BGT.Gap.Power.Rotations
