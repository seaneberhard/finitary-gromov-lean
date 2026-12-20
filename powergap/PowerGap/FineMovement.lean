/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TurnCut

/-! Each transformed probe cell controls the difference of two rotations after subtracting its product with the transformed projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

set_option exponentiation.threshold 25000000

variable {t : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {Y : E ⊗[ℝ] E}
  {V W : Rot E} {P : Submodule ℝ E} {δ : ℝ}

theorem moved_fine (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (near : ‖D*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖D*((finrank ℝ E:ℝ) • mat Y)‖ ≤ 1/100000000 := by
  rw [mul_smul_comm,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left near (by positivity)).trans ?_
  rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num),one_mul]
  have h := strong_dim big dim 3 (by decide)
  have b : (100000000:ℝ) ≤ tower t 3 := by
    have aux : 100000000 ≤ t^3000001 := ((by decide : 100000000 ≤ (6000001:ℕ)^2).trans
      (Nat.pow_le_pow_left big 2)).trans (Nat.pow_le_pow_right (by omega) (by decide))
    simpa using strong_dim big aux 3 (by decide)
  exact (mul_le_mul h b (by norm_num) (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem seen_fine (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ 1/100000000)
    (near : ‖(op V-op W)*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖(op V-op W)*Pᗮ.starProjection‖ ≤ 3/100000000 := by
  let D := op V-op W
  let A := (finrank ℝ E:ℝ) • mat Y
  have eq : D*Pᗮ.starProjection = D*A*Pᗮ.starProjection +
      D*(defect Y*Pᗮ.starProjection) := by
    change D*Pᗮ.starProjection = _ + D*((1-A)*Pᗮ.starProjection)
    rw [← mul_assoc D (1-A),mul_sub D 1 A,mul_one,sub_mul D (D*A),add_sub_cancel]
  have c : ‖D*A*Pᗮ.starProjection‖ ≤ 1/100000000 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      Pᗮ.starProjection_norm_le).trans (moved_fine big dim near))
  have a : ‖D‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have f : ‖D*(defect Y*Pᗮ.starProjection)‖ ≤ 2*(1/100000000) :=
    (norm_mul_le _ _).trans (mul_le_mul a cut (norm_nonneg _) (by norm_num))
  change ‖D*Pᗮ.starProjection‖ ≤ _
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add c f).trans_eq (by norm_num))

theorem turn_fine (big : 6000001 ≤ t) {j : ℕ} (lo : 2 ≤ j) :
    (power t j)⁻¹ ≤ 1/100000000 := by
  rw [← one_div]
  have n : 100000000 ≤ t^j := ((by decide : 100000000 ≤ (6000001:ℕ)^2).trans
    (Nat.pow_le_pow_left big 2)).trans (Nat.pow_le_pow_right (by omega) lo)
  refine one_div_le_one_div_of_le (by norm_num) ?_
  unfold power
  exact_mod_cast n

theorem cell_difference (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ (power t 4)⁻¹)
    {A : Rot E} (near : ‖(op (V*A)-op (W*A))*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖(op V-op W)-(op V-op W)*tilted P A‖ ≤ 3/100000000 := by
  have h := seen_fine big dim (cut.trans (turn_fine big (by decide))) near
  rw [← op_right A,sub_mul,mul_assoc _ (tilted P A),tilted,mul_assoc _ (op A⁻¹),← map_mul,
    inv_mul_cancel,map_one,mul_one,← mul_assoc]
  rw [map_mul,map_mul,← sub_mul,show Pᗮ.starProjection = 1-P.starProjection from
    P.starProjection_orthogonal,mul_sub,mul_one] at h
  exact h

end Sketch
end BGT.Gap.Power.Rotations
