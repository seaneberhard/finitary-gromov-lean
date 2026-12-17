/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotInsert

/-! Inserting an invariant pair intertwines the tensor rotations in the two orders. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

theorem mat_basis_ext {A : Type} [Fintype A] (d : OrthonormalBasis A ℝ F) {T W : E ⊗[ℝ] F}
    (h : ∀ x, mat T (d x) = mat W (d x)) : T = W := by
  rw [← rebuild d T,← rebuild d W]
  exact sum_congr rfl fun i _ => by rw [h i]

theorem slice_insert (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) :
    slice (splitAt j D) b (tails j D) (insertVec b j M X) = M ⊗ₜ[ℝ] X := by
  apply mat_basis_ext (tails j D)
  intro y
  rw [slice,pack_at,mat_pure,InnerProductSpace.rankOne_apply]
  apply mat_basis_ext b
  intro a
  rw [reframe,pack_at,insertVec,map_smul,smul_apply]
  have e : (splitAt j D).symm (a,y) j = a :=
    congrArg Prod.fst ((splitAt j D).apply_symm_apply (a,y))
  rw [e,Equiv.apply_symm_apply]

theorem insert_mono (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) (z : I → E) :
    mat (insertPair b c j M X) (mono b c z) =
      ⟪X,mono b (tails j D) (fun i => z i)⟫ • mat M (z j) := by
  change mat (pack c (insertVec b j M X)) _ = _
  rw [eval_pack,← eval_slice j b (tails j D),slice_insert,mat_pure,
    InnerProductSpace.rankOne_apply,map_smul,smul_apply]

variable [DecidableEq D]

theorem insert_rotate (j : I) (M : E ⊗[ℝ] E) (X : Tail j D) (V : Rot E) :
    rotateFirst b c V (insertPair b c j M X) =
      insertPair b c j (congrIsometry V V M) (liftRot b (tails j D) V X) := by
  apply mat_basis_ext (c.map (liftRot b c V))
  intro x
  rw [OrthonormalBasis.map_apply,rotateFirst,mat_action,insert_entry,lift_basis,insert_mono,
    mat_action,map_smul]
  have e := lift_basis b (tails j D) V (splitAt j D x).2
  change liftRot b (tails j D) V _ =
    mono b (tails j D) (fun i => V (b (x i))) at e
  rw [← e,LinearIsometryEquiv.inner_map_map]

end Sketch
end BGT.Gap.Power.Rotations
