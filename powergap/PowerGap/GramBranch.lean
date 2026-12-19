/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramMarked

/-! At a distinguished slot keep the actual subset size in the deletion cost. -/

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

theorem incident_omit_pos (b : OrthonormalBasis D ℝ E) (J K : E →L[ℝ] E)
    (q : Finset D) (T : (I → D) → ℝ) (i : I) (S : Finset I) :
    0 ≤ omitOne i (incident b J K q T i) S := by
  unfold omitOne
  split
  · exact le_rfl
  exact incident_pos _ _ _ _ _ _ _

theorem branch [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (err : 2*ε ≤ ((2:ℝ)^H)⁻¹)
    (i : I) (B : Finset I) :
    surplus (mark i (values q T)) B ≤
      256*(((B.card:ℝ)+1)*omitOne i (incident b J K q T i) B) +
      32*(finrank ℝ E:ℝ)⁻¹*(down (fun _ => mark i (values q T)) B +
        2*(((B.card:ℝ)+1)*surplus (values q T) B)) + dust H B := by
  have p := values_pos q T
  have y := mark_pos i p
  have z := surplus_pos p B
  have w := incident_omit_pos b J K q T i B
  have n : 0 ≤ down (fun _ => mark i (values q T)) B := sum_nonneg fun _ _ => y _
  have nn : 0 ≤ 256*(((B.card:ℝ)+1)*omitOne i (incident b J K q T i) B) +
      32*(finrank ℝ E:ℝ)⁻¹*(down (fun _ => mark i (values q T)) B +
        2*(((B.card:ℝ)+1)*surplus (values q T) B)) := by positivity
  by_cases e : B = ∅
  · rw [surplus,ite_eq_left e]
    exact add_nonneg nn (dust_pos _ _)
  rw [surplus,ite_eq_right e,mark,omitOne]
  by_cases h : i ∈ B
  · rw [ite_eq_left h]
    exact add_nonneg nn (dust_pos _ _)
  rw [ite_eq_right h]
  by_cases m : B.card < H
  · have a : (insert i B).card ≤ H := by rw [card_insert_of_notMem h]; omega
    have r := rule_sharp s pos g a (mem_insert_self _ _)
    rw [faces_insert q T h,erase_insert h,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one] at r
    rw [omitOne,ite_eq_right h,surplus,ite_eq_right e,values,values]
    have b₁ := mul_nonneg (by positivity : 0 ≤ (finrank ℝ E:ℝ)⁻¹)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) (cut_nonneg q B T))
    linarith only [r,dust_low B err,b₁]
  exact (cut_small q _ norm).trans ((dust_high (le_of_not_gt m)).trans (le_add_of_nonneg_left nn))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
