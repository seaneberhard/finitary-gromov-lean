/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramTests
public import PowerGap.GramWithin
public import PowerGap.GramAcross
public import PowerGap.GramVacant
public import PowerGap.GramRank

/-! Reindex the contraction tests by position and side. -/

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


theorem split_links {Z : Type} [Fintype Z] [DecidableEq Z]
    (i : Z) (f : Z ⊕ Z → ℝ) :
    ∑ j : {a // a ≠ Sum.inl (β := Z) i}, f j.val =
      (∑ j ∈ univ.erase i, f (.inl j)) + ∑ j, f (.inr j) := by
  rw [← sum_subtype (univ.erase (Sum.inl i)) (p := fun j => j ≠ .inl i) (by simp) f,
    sum_erase_eq_sub (mem_univ _),Fintype.sum_sum_type,sum_erase_eq_sub (mem_univ _)]
  ring

omit [Fintype I] in
theorem erase_val (i : S) (f : I → ℝ) :
    ∑ j ∈ univ.erase i, f j.val = ∑ j ∈ S.erase i.val, f j := by
  rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub i.property]
  exact congrArg (fun x => x - f i.val) (sum_attach S f)

theorem erase_small {Z : Type} [Fintype Z] [DecidableEq Z]
    (i : Z) (m : Fintype.card Z ≤ H) :
    ((univ.erase i).card:ℝ) ≤ H := by
  exact_mod_cast (card_le_univ _).trans m

theorem small_colours (J K : E →L[ℝ] E) : (Fintype.card (UnitIndex J K):ℝ) ≤ 4 := by
  exact_mod_cast (Fintype.card_fin _).le.trans (pair_dim J K)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
