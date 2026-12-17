/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProductBasis

/-! The product rotation acts on pure tensors. Evaluating a vector-valued array on the resulting tensor recovers the tests used for the probe argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct ContinuousLinearMap

variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)

theorem lift_pure (V : Rot E) (z : I → E) :
    liftRot b c V (mono b c z) = mono b c (fun i => V (z i)) := by
  let B := c.map (liftRot b c V)
  apply B.repr.injective
  ext x
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]
  unfold B
  rw [OrthonormalBasis.map_apply,LinearIsometryEquiv.inner_map_map,real_inner_comm _ (c x),
    mono_entry,lift_basis,real_inner_comm,mono_inner]
  simp only [V.inner_map_map]

variable [FiniteDimensional ℝ E] (v : (I → D) → E)

omit [DecidableEq D] in
theorem eval_pack (z : I → E) : mat (pack c v) (mono b c z) = test b v z := by
  unfold test
  rw [mono,map_sum]
  simp only [map_smul,pack_at]

def rotateFirst (V : Rot E) := congrIsometry V (liftRot b c V)

def entryLoss (V : Rot E) (x : I → D) :=
  test b v (fun i => V (b (x i))) - V (v x)

theorem displacement (V : Rot E) :
    ‖pack c v - rotateFirst b c V (pack c v)‖^2 = ∑ x, ‖entryLoss b v V x‖^2 := by
  rw [pair_norm (c.map (liftRot b c V))]
  refine sum_congr rfl fun x _ => ?_
  rw [OrthonormalBasis.map_apply,map_sub,sub_apply,rotateFirst,mat_action,pack_at,
    lift_basis,eval_pack,entryLoss]

theorem tracked (V : Rot E) {ε : ℝ}
    (fixed : 2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε) :
    TracksTest b v V ε := by
  intro z h
  let W := liftRot b c V
  have a : ‖mat (pack c v - rotateFirst b c V (pack c v))‖ ≤ ε :=
    (mat_op _).trans (by linarith only [fixed,norm_nonneg (pack c v - rotateFirst b c V (pack c v))])
  have p := (norm_nonneg _).trans a
  have e : ‖W (mono b c z)‖ ≤ (Fintype.card D : ℝ)^Fintype.card I := by
    rw [W.norm_map,mono_norm]
    exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h i)).trans_eq
      (by rw [prod_const,card_univ])
  have q := (mat (pack c v - rotateFirst b c V (pack c v))).le_opNorm (W (mono b c z))
  have l := q.trans (mul_le_mul a e (norm_nonneg _) p)
  unfold W at l
  rwa [map_sub,sub_apply,rotateFirst,mat_action,eval_pack,lift_pure,eval_pack,norm_sub_rev] at l

end Sketch
end BGT.Gap.Power.Rotations
