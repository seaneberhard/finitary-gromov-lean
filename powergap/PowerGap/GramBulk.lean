/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramDust
public import PowerGap.GramHarmonic
public import PowerGap.GramAggregate

/-! Average the local contraction estimate over its anchor. The factor counting possible partners then cancels exactly. -/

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

theorem sharp_rule [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (m : S.card ≤ H) (hi : i ∈ S) :
    pureCut q S T ≤ 256*S.card*incident b J K q T i (S.erase i) +
      32*((finrank ℝ E:ℝ)⁻¹*(faces q T S + S.card*pureCut q (S.erase i) T)) + 2*ε := by
  apply absorb_row (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩))
    (tested_at g m hi) (total_within b J K q T ⟨i,hi⟩ le_rfl _)
  rw [← mul_assoc]
  exact total_across b s pos q T ⟨i,hi⟩

theorem average_bulk [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (S : Finset I) :
    surplus (values q T) S ≤ 256*down (incident b J K q T) S +
      64*(finrank ℝ E:ℝ)⁻¹*faces q T S + dust H S := by
  have nn : 0 ≤ 256*down (incident b J K q T) S +
      64*(finrank ℝ E:ℝ)⁻¹*faces q T S := add_nonneg
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => incident_pos _ _ _ _ _ _ _))
        (mul_nonneg (by positivity) (faces_pos _ _ _))
  by_cases k : S = ∅
  · rw [surplus,ite_eq_left k]
    exact add_nonneg nn (dust_pos _ _)
  rw [surplus,ite_eq_right k,values]
  by_cases m : S.card ≤ H
  · have h := sum_le_sum (s := S) fun i hi => sharp_rule s pos g m hi
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
    have z : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr k))
    refine le_trans ?_ (add_le_add le_rfl (dust_low S err))
    apply le_of_mul_le_mul_left _ z
    unfold down
    unfold faces at *
    linarith only [h]
  exact (cut_small q S norm).trans ((dust_high (le_of_not_ge m)).trans (le_add_of_nonneg_left nn))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
