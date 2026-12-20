/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OffBlock

/-! Recording the remaining operator only inside the exceptional space. -/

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

def compression (P : Submodule ℝ E) (V : Rot E) : P →L[ℝ] P :=
  P.orthogonalProjectionOnto.comp (columns P V)

theorem compression_cost {L : Type} [Finite L] (P : Submodule ℝ E)
    (r : Finset L) (U : L → Rot E) (l : ℕ) :
    cost r (fun i => compression P (U i)) ((2:ℝ)^l)⁻¹ ≤
      2^((l+3)*(finrank ℝ P * finrank ℝ P)) := by
  have c (i) : ‖compression P (U i)‖ ≤ 1 :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      P.orthogonalProjectionOnto_norm_le).trans (columns_le _ _))
  have a := unit_family_cost r (fun i => compression P (U i)) (fun i _ => c i) l
  rwa [← (LinearMap.toContinuousLinearMap : (P →ₗ[ℝ] P) ≃ₗ[ℝ] P →L[ℝ] P).finrank_eq,
    Module.finrank_linearMap] at a

theorem compression_projected
    (recorded : ‖compression P V-compression P W‖ ≤ δ) :
    ‖P.starProjection*(op V-op W)*P.starProjection‖ ≤ δ := by
  let M := compression P V-compression P W
  have eq : P.starProjection*(op V-op W)*P.starProjection =
      P.subtypeL.comp (M.comp P.orthogonalProjectionOnto) := by
    ext x
    simp only [M,compression,columns,comp_apply,sub_apply,mul_apply_eq_comp,
      map_sub,starProjection_apply]
    rfl
  have le : ‖P.subtypeL‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact le_rfl
  rw [eq]
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) le).trans ?_)
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    P.orthogonalProjectionOnto_norm_le).trans recorded)

theorem compression_triangle
    (rec : ‖compression P V-compression P W‖ ≤ ((2:ℝ)^18)⁻¹)
    (left : ‖Pᗮ.starProjection*(op V-op W)‖ ≤ 12/100000)
    (right : ‖(op V-op W)*Pᗮ.starProjection‖ ≤ 6/100000) :
    ‖op V-op W‖ ≤ 3/10000 := by
  let D := op V-op W
  have eq : D = P.starProjection*D*P.starProjection +
      Pᗮ.starProjection*D*P.starProjection+D*Pᗮ.starProjection := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      sub_mul,one_mul,sub_mul,mul_sub D 1 _,mul_one]
    abel
  have g : ‖Pᗮ.starProjection*D*P.starProjection‖ ≤ 12/100000 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      P.starProjection_norm_le).trans left)
  change ‖D‖ ≤ _
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (compression_projected rec) g)) right).trans ?_)
  norm_num

end Sketch
end BGT.Gap.Power.Rotations
