/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleDrop

/-! Recover operator closeness on the full space from the sample and a record on the discarded subspace. -/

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

theorem columns_projected
    (recorded : ‖columns P V-columns P W‖ ≤ δ) :
    ‖(op V-op W)*P.starProjection‖ ≤ δ := by
  have eq : (op V-op W)*P.starProjection =
      (columns P V-columns P W).comp P.orthogonalProjectionOnto := rfl
  rw [eq]
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    P.orthogonalProjectionOnto_norm_le).trans recorded)

theorem moved_scaled (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (near : ‖D*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖D*((finrank ℝ E:ℝ) • mat Y)‖ ≤ 1/10000 := by
  rw [mul_smul_comm,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left near (by positivity)).trans ?_
  rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num),one_mul]
  have h := strong_dim big dim 3 (by decide)
  have b : (10000:ℝ) ≤ tower t 3 := le_trans (by norm_num) (tower_big big 3 (by decide))
  exact (mul_le_mul h b (by norm_num) (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem recovered (big : 6000001 ≤ t) (dim : finrank ℝ E ≤ t^3000001)
    (cut : ‖defect Y*Pᗮ.starProjection‖ ≤ 1/100000)
    (recorded : ‖columns P V-columns P W‖ ≤ ((2:ℝ)^18)⁻¹)
    (near : ‖(op V-op W)*mat Y‖ ≤ (tower t 4)⁻¹) :
    ‖op V-op W‖ ≤ (weak big).ρ 0 := by
  let D := op V-op W
  let A := (finrank ℝ E:ℝ) • mat Y
  have eq : D = D*P.starProjection + D*A*Pᗮ.starProjection +
      D*(defect Y*Pᗮ.starProjection) := by
    change D = _ + D*((1-A)*Pᗮ.starProjection)
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal]
    have ring_id (X Z T : E →L[ℝ] E) :
        X = X*Z + X*T*(1-Z) + X*((1-T)*(1-Z)) := by
      rw [← mul_assoc,mul_sub X 1 T,mul_one,sub_mul,mul_sub X 1 Z,mul_one]
      abel
    exact ring_id _ _ _
  have e₁ : ‖D*P.starProjection‖ ≤ ((2:ℝ)^18)⁻¹ := columns_projected recorded
  have e₂ : ‖D*A*Pᗮ.starProjection‖ ≤ 1/10000 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      Pᗮ.starProjection_norm_le).trans (moved_scaled big dim near))
  have a : ‖D‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op _) (norm_op _)).trans_eq (by norm_num))
  have e₃ : ‖D*(defect Y*Pᗮ.starProjection)‖ ≤ 2*(1/100000) :=
    (norm_mul_le _ _).trans (mul_le_mul a cut (norm_nonneg _) (by norm_num))
  change ‖D‖ ≤ widthAt (t^300000) 3 0
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add e₁ e₂)) e₃).trans ?_)
  norm_num [widthAt]

end Sketch
end BGT.Gap.Power.Rotations
