/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LineGrid

/-! Two sign differences extract the two off-diagonal rectangles. The computation needs only the action on pure tensors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
set_option exponentiation.threshold 25000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J K A : E →L[ℝ] E} {x y z : E} {P Q T : Submodule ℝ E}
  {U V : Rot E}

variable [FiniteDimensional ℝ E]

variable {X Y : E ⊗[ℝ] E} {r s : ℝ}

def crossSlots (P Q : Submodule ℝ E) (X : E ⊗[ℝ] E) :=
  (X - adRot (negateOn P) X) -
    adRot (negateOn Q) (X - adRot (negateOn P) X)

theorem ad_pure (U : Rot E) (x y : E) :
    adRot U (x ⊗ₜ[ℝ] y) = U x ⊗ₜ[ℝ] U y := rfl

theorem negate_difference (P : Submodule ℝ E) (x : E) : x - negateOn P x ∈ P := by
  rw [negateOn,reflection_apply,starProjection_orthogonal,sub_apply,id_apply,
    two_smul,show x - ((x - P.starProjection x + (x - P.starProjection x)) - x) =
      P.starProjection x + P.starProjection x by abel]
  exact P.add_mem (P.starProjection_apply_mem _) (P.starProjection_apply_mem _)

theorem cross_pure (o : P ≤ Qᗮ) (x y : E) :
    crossSlots P Q (x ⊗ₜ[ℝ] y) =
      (x - negateOn P x) ⊗ₜ[ℝ] (y - negateOn Q y) +
      (x - negateOn Q x) ⊗ₜ[ℝ] (y - negateOn P y) := by
  have h : x ⊗ₜ[ℝ] y - negateOn P x ⊗ₜ[ℝ] negateOn P y =
      (x - negateOn P x) ⊗ₜ[ℝ] y +
      negateOn P x ⊗ₜ[ℝ] (y - negateOn P y) := by
    rw [sub_tmul,tmul_sub]; abel
  have w : negateOn P x - negateOn Q (negateOn P x) = x - negateOn Q x := by
    have a := negateOn_fix (o (negate_difference P x))
    rw [map_sub] at a
    calc
      _ = negateOn P x - negateOn Q x + (negateOn Q x - negateOn Q (negateOn P x)) := by abel
      _ = _ := by rw [a]; abel
  rw [crossSlots,ad_pure,h,map_add,ad_pure,ad_pure,
    negateOn_fix (o (negate_difference P x)),negateOn_fix (o (negate_difference P y)),
    ← w,tmul_sub (x - negateOn P x),sub_tmul (negateOn P x)]
  abel

theorem cross_entry (o : P ≤ Qᗮ) (a : x ∈ P) (b : y ∈ Q) (X : E ⊗[ℝ] E) :
    ⟪crossSlots P Q X,y ⊗ₜ[ℝ] x⟫ = 4*⟪X,y ⊗ₜ[ℝ] x⟫ := by
  have m (D : Submodule ℝ E) (v : adRot (negateOn D) (y ⊗ₜ[ℝ] x) = -(y ⊗ₜ[ℝ] x))
      (Z : E ⊗[ℝ] E) :
      ⟪adRot (negateOn D) Z,y ⊗ₜ[ℝ] x⟫ = -⟪Z,y ⊗ₜ[ℝ] x⟫ := by
    have h := (adRot (negateOn D)).inner_map_map Z (y ⊗ₜ[ℝ] x)
    rw [v,inner_neg_right] at h
    linarith
  have p := m P (by rw [ad_pure,negateOn_fix (perp_symmetry o b),negateOn_flip a,tmul_neg])
  have q := m Q (by rw [ad_pure,negateOn_flip b,negateOn_fix (o a),neg_tmul])
  rw [crossSlots,inner_sub_left,q,inner_sub_left,p]
  ring

theorem cross_character (o : P ≤ Qᗮ)
    (a : ∀ x ∈ P, V (U x) = r • U x) (b : ∀ y ∈ Q, V (U y) = s • U y)
    (X : E ⊗[ℝ] E) :
    adRot V (adRot U (crossSlots P Q X)) = (r*s) • adRot U (crossSlots P Q X) := by
  induction X using TensorProduct.inductionOn with
  | tmul x y =>
    rw [cross_pure o,map_add,ad_pure,ad_pure,map_add,ad_pure,ad_pure,
      a _ (negate_difference P x),a _ (negate_difference P y),
      b _ (negate_difference Q x),b _ (negate_difference Q y),
      smul_tmul_smul,smul_tmul_smul,mul_comm s r,
      smul_add]
  | add x y hx hy =>
    have e : crossSlots P Q (x+y) = crossSlots P Q x + crossSlots P Q y := by
      unfold crossSlots
      simp only [map_add,map_sub]; abel
    rw [e,map_add,map_add,hx,hy,smul_add]

end Sketch
end BGT.Gap.Power.Rotations
