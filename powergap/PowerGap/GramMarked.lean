/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramBulk

/-! Deletion identities for subsets carrying one distinguished position. -/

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

omit [Fintype I] in
theorem mark_pos (i : I) {f : Finset I → ℝ} (n : ∀ S, 0 ≤ f S) (S : Finset I) :
    0 ≤ mark i f S := by
  simp only [mark,omitOne]
  split
  · exact le_rfl
  exact n _

omit [Fintype I] in
theorem surplus_pos {f : Finset I → ℝ} (n : ∀ S, 0 ≤ f S) (S : Finset I) :
    0 ≤ surplus f S := by
  unfold surplus
  split
  · exact le_rfl
  exact n _

theorem faces_insert (q : Finset D) (T : (I → D) → ℝ) (hi : i ∉ B) :
    faces q T (insert i B) =
      pureCut q B T + down (fun _ => mark i (values q T)) B := by
  rw [faces,sum_insert hi,erase_insert hi,down]
  refine congrArg (pureCut q B T + ·) (sum_congr rfl fun j hj => ?_)
  have h : j ≠ i := fun e => hi (e ▸ hj)
  rw [mark,omitOne,ite_eq_right (fun a => hi (mem_of_mem_erase a)),erase_insert_of_ne h.symm]
  rfl

theorem mark_zero [Nonempty D] (s : ScalarList J K) (pos : 0 < finrank ℝ E)
    (g : Tested b J K q H ε T) (norm : energy T ≤ 1) (hi : 1 ≤ H) (i : I) :
    mark i (values q T) ∅ ≤ 64*(finrank ℝ E:ℝ)⁻¹ + 2*ε := by
  have y := rule s pos g (show (insert i (∅ : Finset I)).card ≤ H by simpa)
    (mem_insert_self _ _)
  rw [faces_insert q T (notMem_empty i),erase_insert (notMem_empty i)] at y
  simp only [mark,omitOne,values,notMem_empty,ite_false,incident,down,sum_empty,
    show (insert i (∅ : Finset I)).card = 1 by simp,Nat.cast_one] at y ⊢
  linarith only [y,mul_le_mul_of_nonneg_left (cut_small q ∅ norm)
    (by positivity : 0 ≤ (finrank ℝ E:ℝ)⁻¹)]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
