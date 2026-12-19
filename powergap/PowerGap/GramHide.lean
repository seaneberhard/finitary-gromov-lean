/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramPeel

/-! After moving one row to the columns its coordinate restriction can only lower the purity. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {A B C D Z : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z]
  {r u : ℝ}

open Function

variable {I : Type} [Fintype I] [DecidableEq I] {i j k : I}
  {M : D → D → ℝ} {T X Y : (I → D) → ℝ}

variable [DecidableEq D] {q : Finset D} {s t : Finset I}

omit [Fintype I] [Fintype D] in
theorem mask_peel (hi : i ∈ s) (q : Finset D) (x : s → D) :
    mask q x = gate q (peel D hi x).1 * mask q (peel D hi x).2 := by
  let a : s := ⟨i,hi⟩
  unfold mask
  rw [← mul_prod_erase _ _ (mem_univ a)]
  congr 1
  rw [prod_subtype _ (p := fun j => j ≠ a) (by simp),← (rr hi).prod_comp]
  rfl

omit [Fintype I] [Fintype D] in
theorem move_table (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ)
    (x : s → D) (z : Vacant s → D) :
    table q s T x z = gate q (peel D hi x).1 *
      table q (s.erase i) T (peel D hi x).2 ((back D hi).symm ((peel D hi x).1,z)) := by
  rw [table,mask_peel hi,move_layout hi,table,mul_assoc]

def removeRow (hi : i ∈ s) (L : (s → D) → A → ℝ)
    (x : ↥(s.erase i) → D) (p : D × A) := L ((peel D hi).symm (p.1,x)) p.2

theorem remove_cost (hi : i ∈ s) (q : Finset D) (T : (I → D) → ℝ) :
    mass (removeRow hi (table q s T)) ≤ pureCut q (s.erase i) T := by
  refine le_trans ?_ (mass_scale_col (table q (s.erase i) T)
    (fun z => gate q (back D hi z).1) (by intro z; unfold gate; split <;> norm_num))
  refine le_of_eq (mass_equiv (Equiv.refl _) (back D hi).symm ?_)
  intro a b
  rw [removeRow,move_table hi,(peel D hi).apply_symm_apply,(back D hi).apply_symm_apply]
  rfl

omit [Fintype I] [Fintype D] [DecidableEq D] in
theorem peel_update (hi : i ∈ s) (x : s → D) (a : D) :
    peel D hi (update x ⟨i,hi⟩ a) = (a,(peel D hi x).2) := by
  apply Prod.ext
  · exact update_self _ _ _
  funext j
  exact update_of_ne (rr hi j).prop _ _

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
