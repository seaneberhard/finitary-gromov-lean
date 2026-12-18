/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalFees

/-! Numerical room for the simultaneous local and conjugacy tests. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

set_option exponentiation.threshold 1200000

theorem two_steps (big : 600001 ≤ t) (j : ℕ) :
    8*(power t 86290*(2*intermediate t j)) ≤ resolution t j := by
  rw [← inter_step,show 8*(power t 86290*(2*intermediate t j)) =
    16*power t 86290*intermediate t j by ring]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [Nat.cast_ofNat] using dyadic_fits big 86290 16 (by decide) (by decide))
    (dyadic_pos _ _).le

theorem dimension_square (big : 600001 ≤ t) {d : ℝ} (p : 0 ≤ d)
    (u : d ≤ power t 300000) : 64*d^2 ≤ tower t 4 := by
  have h : 64*power t 600000 ≤ tower t 4 := by
    simpa only [Nat.cast_ofNat] using dyadic_fits big 600000 64 (by decide) (by decide)
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p u 2)
    (by norm_num : (0:ℝ) ≤ 64)) ?_
  rw [sq,power_mul]
  exact h

theorem joint_room (big : 600001 ≤ t) (step : j ≤ t^86230) {d : ℝ} (p : 0 ≤ d)
    (u : d ≤ power t 300000) :
    8*d^2*(2*(tower t 4)⁻¹) ≤ 1 ∧
      64*d^2*(tower t 86302)⁻¹ ≤ resolution t j := by
  have a := dimension_square big p u
  refine ⟨?_,(tower_fraction big (by decide : 4 < 86302) (by decide : 86240 < 86302)
    a).trans (fine_floor big step)⟩
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul]
  linarith only [a,sq_nonneg d]

theorem joint_price (big : 600001 ≤ t) {k d : ℕ} (v : k ≤ d*t^63666) :
    t^86303*(k+4*d) ≤ d*t^149970 := by
  have a : k+4*d ≤ d*t^63667 := by
    refine (Nat.add_le_add v le_rfl).trans ?_
    rw [Nat.mul_comm 4,← Nat.mul_add,pow_succ' t 63666]
    have e : 1 ≤ t^63666 := one_le_pow₀ (by omega)
    exact Nat.mul_le_mul_left _ ((by omega : t^63666+4 ≤ 5*t^63666).trans
      (Nat.mul_le_mul_right _ (by omega)))
  refine (Nat.mul_le_mul_left _ a).trans ?_
  rw [mul_left_comm,← pow_add]

end Sketch
end BGT.Gap.Power.Rotations
