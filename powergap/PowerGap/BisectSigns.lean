/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PositiveSum

/-! A disjoint split of a vector sum with error bounded by its sum of squared lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : E →L[ℝ] E} {x : E} {c θ δ : ℝ}
  {I : Type} [Fintype I] {A : I → E →L[ℝ] E}

variable [DecidableEq I]

omit [FiniteDimensional ℝ E] [Fintype I] in
theorem bisect_vectors (f : I → E) (s : Finset I) :
    ∃ a b : Finset I, Disjoint a b ∧ a ∪ b = s ∧
      ‖(∑ i ∈ a, f i) - (∑ i ∈ b, f i)‖^2 ≤ ∑ i ∈ s, ‖f i‖^2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,b,d,rfl,p⟩ := ih
    simp only [mem_union,not_or] at hi
    have n : i ∉ a ∪ b := by simp [hi]
    let y := (∑ j ∈ a, f j) - (∑ j ∈ b, f j)
    change ‖y‖^2 ≤ _ at p
    by_cases t : ⟪y,f i⟫ ≤ 0
    · refine ⟨insert i a,b,disjoint_insert_left.mpr ⟨hi.2,d⟩,by simp,?_⟩
      rw [sum_insert hi.1,sum_insert n,add_comm (f i),add_sub_right_comm,norm_add_sq_real]
      unfold y at t p
      linarith only [t,p]
    · refine ⟨a,insert i b,disjoint_insert_right.mpr ⟨hi.1,d⟩,by simp,?_⟩
      rw [sum_insert hi.2,sum_insert n,add_comm (f i),← sub_sub,norm_sub_sq_real]
      unfold y at t p
      linarith only [t,p]

end Sketch
end BGT.Gap.Power.Rotations
