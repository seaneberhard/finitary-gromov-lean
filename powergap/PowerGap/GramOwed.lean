/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramDown

/-! Disallow a repeated partner and exclude positions already kept after a double deletion. -/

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


variable {S B : Finset I} {T : (I → D) → ℝ} {H : ℕ} {ε : ℝ}

variable {β : ℝ}

def owed (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i j : I) (B : Finset I) :=
  if i ∈ insert j B then 0 else charge b J K q T B i j

theorem owed_pos (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i j : I) (B : Finset I) : 0 ≤ owed b J K q T i j B := by
  unfold owed
  split
  · exact le_rfl
  exact charge_nonneg _ _ _ _ _ _ _ _

theorem down_owed (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : I) :
    down (owed b J K q T i) = omitOne i (incident b J K q T i) := by
  funext B
  by_cases k : i ∈ B
  · rw [omitOne,ite_eq_left k,down]
    exact sum_eq_zero fun j hj => by rw [owed,insert_erase hj,ite_eq_left k]
  rw [omitOne,ite_eq_right k,down,incident]
  exact sum_congr rfl fun j hj => by rw [owed,insert_erase hj,ite_eq_right k]

theorem outside_erase (i : Vacant B) (f : I → ℝ) :
    ∑ j ∈ Bᶜ.erase i.val, f j = ∑ j ∈ univ.erase i, f j.val := by
  rw [sum_erase_eq_sub (mem_compl.mpr i.prop),sum_erase_eq_sub (mem_univ _)]
  rw [sum_subtype Bᶜ (p := fun j => j ∉ B) (by simp) f]

theorem up_owed (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E) (q : Finset D)
    (T : (I → D) → ℝ) (i : Vacant B) :
    up (owed b J K q T i.val) B = ∑ j ∈ univ.erase i, charge b J K q T B i.val j.val := by
  rw [up,← outside_erase i (charge b J K q T B i.val),
    ← sum_erase_add _ _ (mem_compl.mpr i.prop)]
  simp only [owed,mem_insert,i.prop,or_false,ite_true,add_zero]
  exact sum_congr rfl fun j h => by rw [ite_eq_right (Ne.symm (mem_erase.mp h).1)]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
