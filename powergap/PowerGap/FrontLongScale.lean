/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldLift

/-! Error and lift budgets for a long product of words in the field alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


variable {a b z : ℝ}

theorem long_limits (big : 80000 ≤ a) (lt : a ≤ b) (bd : b^2 ≤ z)
    (probe : b⁻¹ ≤ η) (cost : (k:ℝ)*η*a ≤ 1) :
    (k:ℝ)*2 ≤ z ∧ (k:ℝ)*(4*η)+(z^100)⁻¹ ≤ 5*a⁻¹ := by
  have one : 1 ≤ a := by linarith
  have two : 2 ≤ b := by linarith
  have m : 0 < b := by linarith
  have n : 1 ≤ b := by linarith
  have f := one_le_pow₀ (n:=2) n
  have zi := (lt.trans ((le_self_pow₀ n (by decide : 2 ≠ (0:ℕ))).trans bd))
  have p := inv_pos.mpr m
  have d := le_trans p.le probe
  have x := (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg k) d) one).trans cost
  have y : (k:ℝ) ≤ b := by
    have u := (mul_le_mul_of_nonneg_left probe (Nat.cast_nonneg k)).trans x
    rw [← div_eq_mul_inv,div_le_iff₀ m,one_mul] at u
    exact u
  have t : (k:ℝ)*η ≤ a⁻¹ := by
    rw [← one_div,le_div_iff₀ (by linarith : 0 < a)]
    exact cost
  have w := one_div_le_one_div_of_le (by linarith : 0 < a)
    (zi.trans (le_self_pow₀ (f.trans bd) (by decide : 100 ≠ (0:ℕ))))
  rw [one_div,one_div] at w
  refine ⟨?_,by linarith only [t,w]⟩
  exact (mul_le_mul y two (by norm_num) m.le).trans ((sq b).symm.le.trans bd)


end Front
end BGT.Gap.Power.Rotations
