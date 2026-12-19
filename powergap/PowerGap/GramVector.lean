/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramTurn
public import PowerGap.ProductAction

/-! Real arrays and Hilbert vectors have identical simultaneous displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {s : Finset I} (b : OrthonormalBasis D ℝ E) (V : Rot E)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (c : OrthonormalBasis (I → D) ℝ F)

def vector (T : (I → D) → ℝ) : F := ∑ x, T x • c x

omit [FiniteDimensional ℝ F] [DecidableEq D] in
theorem vector_at (T : (I → D) → ℝ) (x : I → D) :
    ⟪vector c T,c x⟫ = T x := by
  classical
  simp [vector,sum_inner,real_inner_smul_left,OrthonormalBasis.inner_eq_ite]

omit [FiniteDimensional ℝ F] [DecidableEq D] in
theorem vector_size (T : (I → D) → ℝ) :
    ‖vector c T‖^2 = energy T := by
  rw [← c.sum_sq_inner_left]
  simp only [vector_at,energy]

omit [FiniteDimensional ℝ E] in
theorem vector_turn (T : (I → D) → ℝ) (x : I → D) :
    ⟪vector c T,liftRot b c V (c x)⟫ = turn b V T x := by
  rw [lift_basis,← c.sum_inner_mul_inner,turn]
  exact sum_congr rfl fun y _ => by rw [vector_at,real_inner_comm,mono_entry,mul_comm]; rfl

omit [FiniteDimensional ℝ E] in
theorem vector_motion (T : (I → D) → ℝ) :
    ‖vector c T - liftRot b c V (vector c T)‖^2 = energy (fun x => T x - turn b V T x) := by
  rw [← (c.map (liftRot b c V)).sum_sq_inner_left,energy]
  refine sum_congr rfl fun x _ => ?_
  change ⟪vector c T - liftRot b c V (vector c T),liftRot b c V (c x)⟫^2 = _
  rw [inner_sub_left,LinearIsometryEquiv.inner_map_map,vector_at,vector_turn,sub_sq_comm]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
