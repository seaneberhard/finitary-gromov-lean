/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramMain
public import PowerGap.TwinRotate

/-! Adjoin the output index as one more scalar variable. -/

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


variable (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)

def optionSlots (I D : Type) : (Option I → D) ≃ D × (I → D) :=
  Equiv.piOptionEquivProd

def scalars (x : Option I → D) := ⟪v (x ∘ some), b (x none)⟫

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem scalar_energy : energy (scalars b v) = ∑ x, ‖v x‖^2 := by
  rw [energy,← (optionSlots I D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact b.sum_sq_inner_left (v x)

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem scalar_turn (V : Rot E) :
    turn b V (scalars b v) = scalars b (twinShift b v V) := by
  funext x
  rw [turn,← (optionSlots I D).symm.sum_comp,Fintype.sum_prod_type,sum_comm,scalars]
  have eq (u : E) : ⟪V.symm u,b (x none)⟫ = ⟪V (b (x none)),u⟫ := by
    rw [← V.inner_map_map (V.symm u) (b (x none)),V.apply_symm_apply,real_inner_comm]
  rw [twinShift,eq,twinApply,inner_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [real_inner_smul_right,← b.sum_inner_mul_inner,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [twinKernel,Fintype.prod_option]
  change (⟪V (b (x none)), b z⟫ * twinKernel b V (x ∘ some) y) * ⟪v y, b z⟫ = _
  rw [real_inner_comm (v y) (b z)]
  ring

theorem scalar_motion {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : OrthonormalBasis (I → D) ℝ F)
    (V : Rot E) (ε : ℝ) (fix : 2*‖pack c v - rotateFirst b c V (pack c v)‖ ≤ ε) :
    4*energy (fun x => scalars b v x - turn b V (scalars b v) x) ≤ ε^2 := by
  rw [scalar_turn]
  have eq : (fun x => scalars b v x - scalars b (twinShift b v V) x) =
      scalars b (fun y => v y - twinShift b v V y) :=
    funext fun x => (inner_sub_left _ _ _).symm
  rw [eq,scalar_energy]
  simp_rw [twin_change b v V]
  rw [← displacement b c]
  linarith only [pow_le_pow_left₀ (by positivity) fix 2]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
