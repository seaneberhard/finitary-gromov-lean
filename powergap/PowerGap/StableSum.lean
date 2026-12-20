/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StableAverage
public import PowerGap.StableCommon

/-! The scalar average is positive, has small range and controls the original projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K A B : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E} {δ ε τ : ℝ}

theorem enlarge_inner (J A : E →L[ℝ] E) (x y : E) :
    ⟪enlarge J A x,y⟫ = ⟪A x,y⟫ + ⟪A (adjoint J x),adjoint J y⟫ := by
  change ⟪A x + J (A (adjoint J x)),y⟫ = _
  rw [inner_add_left,adjoint_inner_right]

theorem enlarge_symm (J : E →L[ℝ] E) (h : A.toLinearMap.IsSymmetric) :
    (enlarge J A).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪enlarge J A x,y⟫ = ⟪x,enlarge J A y⟫
  rw [real_inner_comm _ x,enlarge_inner,enlarge_inner]
  refine congrArg₂ (· + ·) ?_ ?_ <;> exact (h _ _).trans (real_inner_comm _ _)

theorem enlarge_pos (J K : E →L[ℝ] E) (P : Submodule ℝ E) (x : E) :
    ‖P.starProjection x‖^2 ≤ ⟪enlarge J (enlarge K P.starProjection) x,x⟫ := by
  rw [enlarge_inner,enlarge_inner,enlarge_inner]
  simp only [proj_inner]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem enlarge_below (J K : E →L[ℝ] E) (P : Submodule ℝ E) :
    Below (enlarge J (enlarge K P.starProjection)) (forbidden J K P) 0 := by
  intro x hx
  rw [zero_mul]
  apply le_of_eq
  apply (mem_orthogonal _ _).mp hx
  change P.starProjection x + K (P.starProjection (adjoint K x)) +
    J (P.starProjection (adjoint J x) + K (P.starProjection (adjoint K (adjoint J x)))) ∈ _
  rw [map_add,add_add_add_comm]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (P.orthogonalProjectionOnto x).prop
      ⟨_,(P.orthogonalProjectionOnto (adjoint J x)).prop,rfl⟩)
    (Submodule.add_mem_sup ⟨_,(P.orthogonalProjectionOnto (adjoint K x)).prop,rfl⟩
      ⟨_,(P.orthogonalProjectionOnto (adjoint K (adjoint J x))).prop,rfl⟩)

theorem forbidden_eq (j : P.starProjection*J = J*P.starProjection)
    (k : P.starProjection*K = K*P.starProjection) : forbidden J K P = P := by
  have h (V : E →L[ℝ] E) (q : P.starProjection*V = V*P.starProjection) :
      P.map V.toLinearMap ≤ P := by
    rintro _ ⟨x,hx,rfl⟩
    apply starProjection_eq_self_iff.mp
    change (P.starProjection*V) x = V x
    rw [q,mul_apply_eq_comp,starProjection_eq_self_iff.mpr hx]
  have jk : P.starProjection*(J*K) = J*K*P.starProjection := by
    rw [← mul_assoc,j,mul_assoc,k,mul_assoc]
  exact le_antisymm (sup_le (sup_le le_rfl (h J j)) (sup_le (h K k) (h _ jk)))
    ((le_sup_left : P ≤ P ⊔ P.map J.toLinearMap).trans le_sup_left)

end Sketch
end BGT.Gap.Power.Rotations
