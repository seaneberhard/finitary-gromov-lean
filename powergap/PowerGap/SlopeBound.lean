/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ChebyshevSlope

/-! A stable energy bound for the divided difference on the whole square. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {k n : ℕ} {x y : ℝ}

theorem slope_step (x u v t w : ℝ) (a : |x| ≤ 1) (b : |t| ≤ 1) (p : 0 ≤ w)
    (h : (v-x*u)^2+(1-x^2)*u^2 ≤ w^2) :
    ((2*x*v-u+2*t)-x*v)^2 + (1-x^2)*v^2 ≤ (w+2)^2 := by
  have xx : 0 ≤ 1-x^2 := by nlinarith [sq_abs x, abs_nonneg x]
  have e : (x*v-u)^2+(1-x^2)*v^2 ≤ w^2 := by linear_combination h
  have f : |x*v-u| ≤ w := by
    rw [← sq_le_sq₀ (abs_nonneg _) p,sq_abs]
    exact (le_add_of_nonneg_right (mul_nonneg xx (sq_nonneg v))).trans e
  have g : (x*v-u)*t ≤ w :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul f b (abs_nonneg _) p)
  have k : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  linear_combination e + 4*g + 4*k

theorem turnSlope_energy (n : ℕ) (a : |x| ≤ 1) (b : |y| ≤ 1) :
    (turnSlope (n+1) x y - x*turnSlope n x y)^2 +
      (1-x^2)*(turnSlope n x y)^2 ≤ (2*(n:ℝ)+1)^2 := by
  induction n with
  | zero => simp [turnSlope]
  | succ n ih =>
    rw [turnSlope]
    push_cast
    rw [show 2*((n:ℝ)+1)+1 = (2*(n:ℝ)+1)+2 by ring]
    exact slope_step _ _ _ _ _ a (turnCos_le _ b) (by positivity) ih

theorem turnSlope_le (n : ℕ) (a : |x| ≤ 1) (b : |y| ≤ 1) :
    |turnSlope n x y| ≤ (n:ℝ)^2 := by
  induction n with
  | zero => simp [turnSlope]
  | succ n ih =>
    have xx : 0 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    have z : |turnSlope (n+1) x y-x*turnSlope n x y| ≤ 2*(n:ℝ)+1 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
      exact (le_add_of_nonneg_right (mul_nonneg xx (sq_nonneg _))).trans (turnSlope_energy n a b)
    have u := abs_sub_abs_le_abs_sub (turnSlope (n+1) x y) (x*turnSlope n x y)
    rw [abs_mul] at u
    have v := mul_le_mul a ih (abs_nonneg _) (by norm_num)
    push_cast
    linarith only [z,u,v]

end Sketch
end BGT.Gap.Power.Rotations
