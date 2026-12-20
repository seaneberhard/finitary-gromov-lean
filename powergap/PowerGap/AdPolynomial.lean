/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JetTable

/-! A coefficient of the conjugation action is quadratic in the entries of the rotation. Squaring the distance to a subspace costs degree four. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W U : Rot E} {A B : E →L[ℝ] E} {r s ε δ : ℝ}
  {n k m q : ℕ} {H : Submodule ℝ (E →L[ℝ] E)}

open ContinuousLinearMap InnerProductSpace
variable [FiniteDimensional ℝ E]
  {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {T : Submodule ℝ (E ⊗[ℝ] E)}
  {law : Law E} {t : ℕ}

theorem adj_coefficient (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    PolyTest 2 (dR E ^ 3) (fun U : Rot E => ⟪adRot U X,Y⟫) := by
  let b := stdOrthonormalBasis ℝ E
  have m := (test_op.mul (MatrixTest.fixed ((mat_op X).trans x))).mul test_op.adj
  have a (i) : ‖mat Y (b i)‖ ≤ 1 := ((mat Y).le_opNorm _).trans (by
    rw [b.orthonormal.norm_eq_one,mul_one]
    exact (mat_op Y).trans y)
  have h := poly_sum (I := Fin (finrank ℝ E)) univ fun i _ =>
    m (b i) (mat Y (b i)) (b.orthonormal.norm_eq_one i).le (a i)
  have u (U : Rot E) : mat (adRot U X) =
      op U * mat X * adjoint (op U) := by
    rw [adj_op_inv]
    exact mat_act U X
  simp_rw [pair_inner b,u]
  simp only [card_univ,Fintype.card_fin] at h
  exact h.weaken le_rfl (by unfold dR; exact le_of_eq (by ring))

theorem adj_coefficient_rev (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    PolyTest 2 (dR E ^ 3) (fun U : Rot E => ⟪adRot U⁻¹ X,Y⟫) := by
  have e (U : Rot E) : ⟪adRot U⁻¹ X,Y⟫ = ⟪adRot U Y,X⟫ := by
    rw [map_inv,← (adRot U).inner_map_map,real_inner_comm]
    change ⟪_,adRot U ((adRot U).symm X)⟫ = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  simp_rw [e]
  exact adj_coefficient y x

theorem project_norm_formula {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Submodule ℝ F) (v : F) :
    ‖S.starProjection v‖^2 =
      ∑ i, ⟪v,((stdOrthonormalBasis ℝ S) i : F)⟫^2 := by
  let b := stdOrthonormalBasis ℝ S
  change ‖S.orthogonalProjectionOnto v‖^2 = _
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i),← sq,real_inner_comm]
  change ⟪S.starProjection v,(b i : F)⟫^2 = _
  rw [inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (b i).prop]

theorem polynomial_projection (T : Submodule ℝ (E ⊗[ℝ] E)) (x : ‖X‖ ≤ 1) :
    PolyTest 4 (dR T * dR E^6)
      (fun U : Rot E => ‖T.starProjection (adRot U⁻¹ X)‖^2) := by
  let b := stdOrthonormalBasis ℝ T
  have p (i) := adj_coefficient_rev x
    (show ‖(b i : E ⊗[ℝ] E)‖ ≤ 1 from (b.orthonormal.norm_eq_one i).le)
  have h := poly_sum (I := Fin (finrank ℝ T)) univ fun i _ => (p i).mul (p i)
  simp_rw [project_norm_formula T,sq]
  simp only [card_univ,Fintype.card_fin,← pow_add] at h
  exact h

end Sketch
end BGT.Gap.Power.Rotations
