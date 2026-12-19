/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramTwo

/-! Removal of one or two positions in a tested array. -/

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


theorem tested_at {i : I} (g : Tested b J K q H ε T) (m : S.card ≤ H) (hi : i ∈ S) :
    pureCut q S T ≤ 8*((∑ j ∈ univ.erase (⟨i,hi⟩ : S), costAt b J K q T S ⟨i,hi⟩ (.inl j)) +
      ∑ j, costAt b J K q T S ⟨i,hi⟩ (.inr j)) + ε := by
  have a := g S m ⟨i,hi⟩
  rw [links,Fintype.sum_prod_type] at a
  rw [← split_links (⟨i,hi⟩ : S) (costAt b J K q T S ⟨i,hi⟩)]
  exact a

theorem absorb_row {a b c d e f z : ℝ} (p : 0 < z)
    (x : a ≤ 8*(b+c) + e)
    (y : 2*(32*z)*b ≤ z*(4*a) + (32*z)^2*d) (w : c ≤ 2*f) :
    a ≤ 256*z*d + 32*f + 2*e := by
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_left x p.le,y,mul_le_mul_of_nonneg_left w p.le]

theorem rule [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (m : S.card ≤ H) (hi : i ∈ S) :
    pureCut q S T ≤ 256*H*incident b J K q T i (S.erase i) +
      32*((finrank ℝ E:ℝ)⁻¹*(faces q T S + S.card*pureCut q (S.erase i) T)) + 2*ε := by
  apply absorb_row (Nat.cast_pos.mpr ((card_pos.mpr ⟨i,hi⟩).trans_le m))
    (tested_at g m hi) (total_within b J K q T ⟨i,hi⟩ m _)
  rw [← mul_assoc]
  exact total_across b s pos q T ⟨i,hi⟩

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
