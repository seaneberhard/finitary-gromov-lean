/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningCell
public import PowerGap.JointScales

/-! Numerical budgets for simultaneous tests on the first, shorter interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1200000

theorem opening_floor (big : 600001 ≤ t) (a : j ≤ t^63800) :
    (tower t 63810)⁻¹ ≤ resolution t j := by
  have p : 1 ≤ t^63800 := Nat.one_le_pow _ _ (by omega)
  have k : 2*j+1 ≤ t^63801 := by
    rw [pow_succ' t 63800]
    exact le_trans (by omega : 2*j+1 ≤ 3*t^63800) (Nat.mul_le_mul_right _ (by omega))
  exact (inv_le_inv₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _)).mpr
    (tensor_power big k (by decide))

theorem opening_fit (big : 600001 ≤ t) :
    1+(tower t 64902)⁻¹ ≤ 2^(t^64903)*(tower t 64902)⁻¹ := by
  have a : (tower t 64902)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (tower_one _ _)
  apply le_trans (by linarith only [a] : 1+(tower t 64902)⁻¹ ≤ 2)
  rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
  exact (mul_le_mul_of_nonneg_right
    ((by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big 64902 (by decide)))
    (tower_pos _ _).le).trans (radix_product big (by decide : 64902 < 64903) (by decide))

theorem opening_room (big : 600001 ≤ t) (step : j ≤ t^63800) {d : ℝ} (p : 0 ≤ d)
    (u : d ≤ power t 300000) :
    8*d^2*(2*(tower t 4)⁻¹) ≤ 1 ∧
      64*d^2*(tower t 64902)⁻¹ ≤ resolution t j := by
  have a := dimension_square big p u
  refine ⟨?_,(tower_fraction big (by decide : 4 < 64902) (by decide : 63810 < 64902)
    a).trans (opening_floor big step)⟩
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul]
  linarith only [a,sq_nonneg d]

theorem opening_price (big : 600001 ≤ t) {k d : ℕ} (v : k ≤ d*t^128570) :
    t^64903*(k+4*d) ≤ d*t^193474 := by
  have a : k+4*d ≤ d*t^128571 := by
    refine (Nat.add_le_add v le_rfl).trans ?_
    rw [Nat.mul_comm 4,← Nat.mul_add,pow_succ' t 128570]
    have e : 1 ≤ t^128570 := one_le_pow₀ (by omega)
    exact Nat.mul_le_mul_left _ ((by omega : t^128570+4 ≤ 5*t^128570).trans
      (Nat.mul_le_mul_right _ (by omega)))
  refine (Nat.mul_le_mul_left _ a).trans ?_
  rw [mul_left_comm,← pow_add]

theorem opening_steps {v : ℕ} (top : v ≤ 31890) (big : 600001 ≤ t) (j : ℕ) :
    8*(power t (2*v)*(2*intermediate t j)) ≤ resolution t j := by
  rw [← inter_step,show 8*(power t (2*v)*(2*intermediate t j)) =
    16*power t (2*v)*intermediate t j by ring]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [Nat.cast_ofNat] using dyadic_fits big (2*v) 16 (by omega) (by decide))
    (dyadic_pos _ _).le

theorem opening_coarse (big : 600001 ≤ t) (lo : 278997 ≤ e) (j : ℕ) :
    startRadius t ≤ coarse t e j :=
  (inv_anti₀ (tower_pos _ _) (tower_mono big (by omega : 300030-e ≤ 21400))).trans
    (le_max_right _ _)

theorem opening_motion {v : ℕ} (top : v ≤ 31890) (big : 600001 ≤ t) (j : ℕ) :
    power t (2*v) * intermediate t j ≤ openingLimit t := by
  have a := (inter_step t j).le.trans (dyadic_small _ _)
  rw [openingLimit,invPower,← one_div,le_div_iff₀ (power_pos big _),mul_right_comm,power_mul]
  exact (mul_le_mul_of_nonneg_right
    (polynomial_le_tower big (by omega : 2*v+21386 ≤ 10000000) 4 (by decide)) (dyadic_pos _ _).le).trans a

theorem opening_price_sum {v : ℕ} (top : v ≤ 31890) (big : 600001 ≤ t) (d : ℕ) :
    d*t^193474 + d*t^((257455-2*v)+5) ≤ d*t^(257465-2*v) := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (power_add (by omega) (by omega) (by omega))

end Sketch
end BGT.Gap.Power.Rotations
