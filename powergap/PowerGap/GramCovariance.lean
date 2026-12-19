/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramTurn
public import PowerGap.GramMirror
public import PowerGap.GramShadow

/-! The unscreened reduced matrix is equivariant and its screening is the doubled array. -/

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

def reduced (s : Finset I) (T : (I → D) → ℝ) := mirror (pair (layout s T) (layout s T))

theorem reduced_shadow (q : Finset D) (s : Finset I) (T : (I → D) → ℝ) :
    shadow q (reduced s T) = doubled q s T := by
  funext x
  simp only [shadow,doubled,reduced,mirror,pair,table,mask,Fintype.prod_sum_type,mul_sum]
  exact sum_congr rfl fun z _ => by simp only [Function.comp_apply]; ring

omit [FiniteDimensional ℝ E] in
theorem turn_reduced (s : Finset I) (T : (I → D) → ℝ) :
    turn b V (reduced s T) = reduced s (turn b V T) := by
  let e := Equiv.sumArrowEquivProdArrow (↥s) (↥s) D
  funext x
  rw [turn,← e.symm.sum_comp,Fintype.sum_prod_type,reduced,reduced,mirror,turn_pair]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have ea : (e.symm (u,v)) ∘ Sum.inl = u :=
    congrArg Prod.fst (e.apply_symm_apply (u,v))
  have eb : (e.symm (u,v)) ∘ Sum.inr = v :=
    congrArg Prod.snd (e.apply_symm_apply (u,v))
  have t (a c : s ⊕ s → D) : twinKernel b V a c =
      twinKernel b V (a ∘ Sum.inl) (c ∘ Sum.inl) *
      twinKernel b V (a ∘ Sum.inr) (c ∘ Sum.inr) := by
    rw [twinKernel,Fintype.prod_sum_type]
    rfl
  rw [t,mirror,ea,eb]

omit [DecidableEq D] in
theorem reduced_small {T : (I → D) → ℝ} (hq : energy T ≤ 1) (s : Finset I) :
    energy (reduced s T) ≤ 1 := by
  rw [reduced,mirror_energy]
  refine (mass_le _).trans ?_
  rw [area_layout]
  exact (_root_.sq_le (ep T) hq).trans hq

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
