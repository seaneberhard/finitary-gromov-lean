/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FourParts

/-! Changing the order of the four parts gives the three splittings required for the intersection estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {I D : Type} [Fintype I] [DecidableEq I]

theorem cooperates_common (s t : Finset I) :
    Cooperates (s ∩ t) (fourParts s t D) := by
  intro x y
  apply (fourParts s t D).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    exact ite_eq_left i.property
  · funext i
    exact ite_eq_right fun u => (mem_sdiff.mp i.property).2 (mem_inter.mp u).2
  · funext i
    exact ite_eq_right fun u => (mem_sdiff.mp i.property).2 (mem_inter.mp u).1
  funext i
  exact ite_eq_right fun u => mem_compl.mp i.property (mem_union_left _ (mem_inter.mp u).1)

theorem cooperates_west (s t : Finset I) :
    Cooperates s (west (fourParts s t D)) := by
  intro x y
  apply (west (fourParts s t D)).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext i
    exact ite_eq_left (mem_inter.mp i.property).1
  · funext i
    exact ite_eq_left (mem_sdiff.mp i.property).1
  · funext i
    exact ite_eq_right (mem_sdiff.mp i.property).2
  funext i
  exact ite_eq_right fun u => mem_compl.mp i.property (mem_union_left _ u)

theorem cooperates_east (s t : Finset I) :
    Cooperates t (east (fourParts s t D)) := by
  intro x y
  apply (east (fourParts s t D)).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext i
    exact ite_eq_left (mem_inter.mp i.property).2
  · funext i
    exact ite_eq_left (mem_sdiff.mp i.property).1
  · funext i
    exact ite_eq_right (mem_sdiff.mp i.property).2
  funext i
  exact ite_eq_right fun u => mem_compl.mp i.property (mem_union_right _ u)

end Sketch
end BGT.Gap.Power.Rotations
