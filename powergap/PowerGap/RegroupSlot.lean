/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SlotInsert
public import PowerGap.ProductAction

/-! An isometric regrouping that puts any chosen tensor slot first and preserves the rotation action. -/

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

def focusAt (j : I) : F ≃ₗᵢ[ℝ] (E ⊗[ℝ] Tail j D) :=
  c.equiv (b.tensorProduct (tails j D)) (splitAt j D)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem focus_basis (j : I) (x : I → D) :
    focusAt b c j (c x) = b (x j) ⊗ₜ[ℝ] tails j D (splitAt j D x).2 := by
  rw [focusAt,OrthonormalBasis.equiv_apply_basis,OrthonormalBasis.tensorProduct_apply']
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem focus_pure (j : I) (z : I → E) :
    focusAt b c j (mono b c z) = z j ⊗ₜ[ℝ] mono b (tails j D) (fun i => z i) := by
  let B := c.map (focusAt b c j)
  apply B.repr.injective
  ext x
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]
  unfold B
  rw [OrthonormalBasis.map_apply,LinearIsometryEquiv.inner_map_map,real_inner_comm _ (c x),
    focus_basis,real_inner_comm _ (_ ⊗ₜ[ℝ] _),inner_tmul,mono_entry,mono_entry]
  change _ = ⟪z j,b (x j)⟫ * ∏ l : {i // i ≠ j}, ⟪z l,b (x l)⟫
  rw [← prod_subtype (univ.erase j) (p := fun i => i ≠ j) (by simp)
    (fun i => ⟪z i,b (x i)⟫),mul_prod_erase _ (fun i => ⟪z i,b (x i)⟫) (mem_univ j)]

variable [DecidableEq D]

omit [FiniteDimensional ℝ E] in
theorem focus_rotate (j : I) (V : Rot E) (T : F) :
    focusAt b c j (liftRot b c V T) = rotateFirst b (tails j D) V (focusAt b c j T) := by
  rw [← c.sum_repr' T]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun x _ => ?_
  rw [lift_basis,focus_pure,focus_basis]
  change _ = ⟪c x,T⟫ • (V (b (x j)) ⊗ₜ[ℝ] liftRot b (tails j D) V (tails j D (splitAt j D x).2))
  rw [lift_basis]
  rfl

end Sketch
end BGT.Gap.Power.Rotations
