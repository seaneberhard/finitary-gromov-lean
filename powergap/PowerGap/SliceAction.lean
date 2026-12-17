/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProductAction

/-! Regrouping one input with the output leaves the norm of the displacement unchanged. This works for each input and the same tensor. -/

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
  (j : I) (b : OrthonormalBasis D ℝ E)
  (c : OrthonormalBasis ({i // i ≠ j} → D) ℝ F) (v : (I → D) → E)

theorem eval_slice (z : I → E) :
    mat (mat (slice (splitAt j D) b c v) (mono b c (fun l => z l))) (z j) =
      test b v z := by
  rw [mat_slice,slice_assoc,pack,map_sum,_root_.sum_apply,test]
  rw [← (splitAt j D).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply,mat_pure,InnerProductSpace.rankOne_apply,
    OrthonormalBasis.tensorProduct_apply',real_inner_comm,inner_tmul,mono_entry]
  change (⟪z j,b (x j)⟫ * ∏ l : {i // i ≠ j}, ⟪z l,b (x l)⟫) • v x = _
  rw [← prod_subtype (univ.erase j) (p := fun i => i ≠ j) (by simp)
    (fun i => ⟪z i,b (x i)⟫),mul_prod_erase _ (fun i => ⟪z i,b (x i)⟫) (mem_univ j)]

variable [DecidableEq D]

theorem slice_entry (V : Rot E) (x : I → D) :
    let S := slice (splitAt j D) b c v
    let W := liftRot b c V
    let p := splitAt j D x
    mat (mat (S-congrIsometry (congrIsometry V V) W S) (W (c p.2))) (V (b p.1)) =
      entryLoss b v V x := by
  dsimp only
  rw [map_sub,sub_apply,mat_action,map_sub,sub_apply,mat_action,lift_basis]
  change mat (mat (slice (splitAt j D) b c v)
      (mono b c (fun l => V (b (x l))))) (V (b (x j))) - _ = _
  rw [eval_slice j b c v (fun i => V (b (x i))),slice,pack_at,reframe,pack_at,
    Prod.eta (splitAt j D x),Equiv.symm_apply_apply]
  rfl

theorem slice_displacement (V : Rot E) :
    let S := slice (splitAt j D) b c v
    ‖S-congrIsometry (congrIsometry V V) (liftRot b c V) S‖^2 =
      ∑ x, ‖entryLoss b v V x‖^2 := by
  dsimp only
  rw [pair_norm (c.map (liftRot b c V))]
  simp_rw [pair_norm (b.map V),OrthonormalBasis.map_apply]
  rw [sum_comm,← Fintype.sum_prod_type' (fun a y =>
    ‖mat (mat (slice (splitAt j D) b c v -
      congrIsometry (congrIsometry V V) (liftRot b c V) (slice (splitAt j D) b c v))
        (liftRot b c V (c y))) (V (b a))‖^2)]
  symm
  refine Fintype.sum_equiv (splitAt j D) _ _ fun x => ?_
  exact congrArg (fun z : E => ‖z‖^2) (slice_entry j b c v V x).symm

end Sketch
end BGT.Gap.Power.Rotations
