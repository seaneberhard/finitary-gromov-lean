/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramDust
public import PowerGap.GramHarmonic
public import PowerGap.GramAggregate

/-! A one- and two-position recursion for all nonempty subsets. -/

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

theorem face_dom (q : Finset D) (T : (I → D) → ℝ) (m : S.card ≤ H) (hi : i ∈ S) :
    faces q T S + S.card*pureCut q (S.erase i) T ≤ 2*H*faces q T S := by
  have b : pureCut q (S.erase i) T ≤ faces q T S :=
    single_le_sum (f := fun j => pureCut q (S.erase j) T) (fun _ _ => cut_nonneg _ _ _) hi
  have a : (1:ℝ)+S.card ≤ 2*H := by
    have := card_pos.mpr ⟨i,hi⟩
    exact_mod_cast (show 1+S.card ≤ 2*H by omega)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))).trans
    (by rw [← one_add_mul]; exact mul_le_mul_of_nonneg_right a (faces_pos _ _ _))

theorem bulk [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (S : Finset I) :
    surplus (values q T) S ≤ 256*H*down (incident b J K q T) S +
      64*H*(finrank ℝ E:ℝ)⁻¹*faces q T S + dust H S := by
  have nn : 0 ≤ 256*H*down (incident b J K q T) S +
      64*H*(finrank ℝ E:ℝ)⁻¹*faces q T S := add_nonneg
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => incident_pos _ _ _ _ _ _ _))
        (mul_nonneg (by positivity) (faces_pos _ _ _))
  by_cases k : S = ∅
  · rw [surplus,ite_eq_left k]
    exact add_nonneg nn (dust_pos _ _)
  rw [surplus,ite_eq_right k,values]
  by_cases m : S.card ≤ H
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr k
    refine (rule s pos g m hi).trans (add_le_add (add_le_add ?_ ?_) (dust_low S err))
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact single_le_sum (f := fun j => incident b J K q T j (S.erase j))
        (fun _ _ => incident_pos _ _ _ _ _ _ _) hi
    have r := mul_le_mul_of_nonneg_left (face_dom q T m hi)
      (by positivity : 0 ≤ (finrank ℝ E:ℝ)⁻¹)
    linarith only [r]
  exact (cut_small q S norm).trans ((dust_high (le_of_not_ge m)).trans (le_add_of_nonneg_left nn))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
