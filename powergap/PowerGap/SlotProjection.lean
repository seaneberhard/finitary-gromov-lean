/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RegroupSlot
public import PowerGap.PairResolution

/-! Projecting in any chosen slot acts dually on that coordinate of every product tensor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open Submodule TensorProduct ContinuousLinearMap
variable {I D E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : OrthonormalBasis D ℝ E) (c : OrthonormalBasis (I → D) ℝ F)
  {J K : E →L[ℝ] E} {V : Rot E}

variable (Q : Submodule ℝ E)

def projSlot (j : I) (T : F) : F :=
  (focusAt b c j).symm (firstOp Q.starProjection (focusAt b c j T))

omit [FiniteDimensional ℝ F] in
theorem proj_slot_dist (j : I) (T W : F) :
    ‖projSlot b c Q j T - projSlot b c Q j W‖ ≤ ‖T-W‖ := by
  rw [projSlot,projSlot,← map_sub,LinearIsometryEquiv.norm_map,← first_sub,← map_sub]
  exact (first_contract _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)

omit [FiniteDimensional ℝ F] in
theorem proj_slot_loss (j : I) (T : F) :
    ‖T-projSlot b c Q j T‖ = ‖firstOp Qᗮ.starProjection (focusAt b c j T)‖ := by
  rw [← (focusAt b c j).norm_map (T - _),map_sub,projSlot,LinearIsometryEquiv.apply_symm_apply,
    first_orth]

theorem first_pure (Q : Submodule ℝ E) (x : E) (w : F) :
    firstOp Q.starProjection (x ⊗ₜ[ℝ] w) = Q.starProjection x ⊗ₜ[ℝ] w := by
  apply mat_injective
  ext y
  rw [first_apply,mat_pure,mat_pure,InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply,map_smul]

omit [FiniteDimensional ℝ F] in
theorem proj_slot_test (j : I) (T : F) (z : I → E) :
    ⟪projSlot b c Q j T,mono b c z⟫ =
      ⟪T,mono b c (Function.update z j (Q.starProjection (z j)))⟫ := by
  rw [← (focusAt b c j).inner_map_map (projSlot _ _ _ _ _) _,projSlot,
    LinearIsometryEquiv.apply_symm_apply,first_move,focus_pure,first_pure,
    ← (focusAt b c j).inner_map_map T _,focus_pure,Function.update_self]
  have e : (fun i : {i // i ≠ j} => Function.update z j (Q.starProjection (z j)) i) =
      fun i : {i // i ≠ j} => z i := by
    funext i
    exact Function.update_of_ne i.prop _ _
  rw [e]

omit [FiniteDimensional ℝ F] in
theorem proj_slots (T : F) (s : Finset I) :
    ∃ X : F, ‖T-X‖ ≤ ∑ i ∈ s, ‖firstOp Qᗮ.starProjection (focusAt b c i T)‖ ∧
      ∀ z : I → E, ⟪X,mono b c z⟫ =
        ⟪T,mono b c (fun i => if i ∈ s then Q.starProjection (z i) else z i)⟫ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨T,by simp,fun _ => by simp⟩
  | @insert j s hj ih =>
    obtain ⟨Y,d,u⟩ := ih
    refine ⟨projSlot b c Q j Y,?_,fun z => ?_⟩
    · rw [sum_insert hj,← proj_slot_loss]
      exact (norm_sub_le_norm_sub_add_norm_sub T (projSlot b c Q j T) _).trans
        (add_le_add le_rfl ((proj_slot_dist _ _ _ _ _ _).trans d))
    rw [proj_slot_test,u]
    congr 2
    funext i
    by_cases e : i = j
    · subst i; simp [hj]
    simp [e]

variable [DecidableEq D]

theorem telescope_slots (v : ∀ x ∈ Q, V x = x) (T : F) :
    ‖T-liftRot b c V T‖ ≤ ∑ j,
      ‖firstOp Qᗮ.starProjection (focusAt b c j (T-liftRot b c V T))‖ := by
  obtain ⟨X,d,u⟩ := proj_slots b c Q (T-liftRot b c V T) univ
  have e (x : I → D) : ⟪X,c x⟫ = 0 := by
    rw [← mono_basis b c x,u]
    simp only [mem_univ,ite_true]
    let z := fun i => Q.starProjection (b (x i))
    have h : liftRot b c V (mono b c z) = mono b c z := by
      rw [lift_pure]
      exact congrArg (mono b c) (funext fun i => v _ (Q.orthogonalProjectionOnto _).prop)
    change ⟪_ - _,mono b c z⟫ = _
    rw [inner_sub_left]
    have t := (liftRot b c V).inner_map_map T (mono b c z)
    rw [h] at t
    rw [t,sub_self]
  have z : X = 0 := by
    rw [← c.sum_repr' X]
    exact sum_eq_zero fun i _ => by rw [real_inner_comm,e,zero_smul]
  rwa [z,sub_zero] at d

end Sketch
end BGT.Gap.Power.Rotations
