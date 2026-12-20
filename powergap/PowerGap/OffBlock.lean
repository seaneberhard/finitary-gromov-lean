/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleCover

/-! Control the two off-diagonal blocks of a relative letter by the same observation. -/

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

theorem moved_refined (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (near : ‖D*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖D*((finrank ℝ E:ℝ) • mat Y)‖ ≤ 1/100000 := by
  rw [mul_smul_comm,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left near (by positivity)).trans ?_
  rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num),one_mul]
  have h := strong_dim big dim 3 (by decide)
  have b : (100000:ℝ) ≤ tower t 3 := by
    have aux : 100000 ≤ t^3000001 := (show 100000 ≤ t by omega).trans
      (Nat.le_self_pow (by decide) t)
    simpa using strong_dim big aux 3 (by decide)
  exact (mul_le_mul h b (by norm_num) (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem seen_complement (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ 1/100000)
    (near : ‖(op V-op W)*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖(op V-op W)*Pᗮ.starProjection‖ ≤ 3/100000 := by
  let D := op V-op W
  let A := (finrank ℝ E:ℝ) • mat Y
  have eq : D*Pᗮ.starProjection = D*A*Pᗮ.starProjection +
      D*(defect Y*Pᗮ.starProjection) := by
    change D*Pᗮ.starProjection = _ + D*((1-A)*Pᗮ.starProjection)
    rw [← mul_assoc D (1-A),mul_sub D 1 A,mul_one,sub_mul D (D*A),add_sub_cancel]
  have c : ‖D*A*Pᗮ.starProjection‖ ≤ 1/100000 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      Pᗮ.starProjection_norm_le).trans (moved_refined big dim near))
  have a : ‖D‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have f : ‖D*(defect Y*Pᗮ.starProjection)‖ ≤ 2*(1/100000) :=
    (norm_mul_le _ _).trans (mul_le_mul a cut (norm_nonneg _) (by norm_num))
  change ‖D*Pᗮ.starProjection‖ ≤ _
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add c f).trans_eq (by norm_num))

theorem two_sides (V : Rot E) (P : Submodule ℝ E) :
    ‖P.starProjection*(op V-1)‖ = ‖(op V-1)*P.starProjection‖ := by
  rw [← adjoint.norm_map (P.starProjection*(op V-1)),transpose_mul,proj_adj,
    map_sub,counit,adjoint_one]
  change ‖(op V⁻¹-1)*P.starProjection‖ = _
  rw [← op_left V ((op V⁻¹-1)*P.starProjection),
    ← mul_assoc,mul_sub,← map_mul,mul_inv_cancel,map_one,mul_one,← neg_sub (op V),neg_mul,norm_neg]

theorem anchored_motion {A : Rot E}
    (b : ‖(op V-op A)*P.starProjection‖ ≤ δ) :
    ‖P.starProjection*(op (A⁻¹*V)-1)‖ ≤ δ := by
  rw [two_sides,← op_left A,← mul_assoc,mul_sub,← map_mul,mul_inv_cancel_left,mul_one]
  exact b

end Sketch
end BGT.Gap.Power.Rotations
