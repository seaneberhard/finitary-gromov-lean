/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandPinch

/-! The cost of enforcing a finite list of commuting reflection symmetries adds linearly. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

variable {I : Type} [DecidableEq I] {s : Finset I} {R : I → Rot E}

omit [FiniteDimensional ℝ E] in
theorem symmetrize_family (square : ∀ i ∈ s, R i * R i = 1)
    (com : ∀ i ∈ s, ∀ j ∈ s, op (R i)*op (R j) = op (R j)*op (R i))
    (err : ∀ i ∈ s, commError A (R i) ≤ δ) :
    ∃ B : E →L[ℝ] E, ‖B‖ ≤ ‖A‖ ∧ ‖B-A‖ ≤ s.card*δ ∧
      (∀ i ∈ s, B*op (R i) = op (R i)*B) ∧
      ∀ V : Rot E, (∀ i ∈ s, op V*op (R i) = op (R i)*op V) →
        commError B V ≤ commError A V := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A,le_rfl,by simp,by simp,fun _ _ => le_rfl⟩
  | @insert i s hi ih =>
    have inc : s ⊆ insert i s := subset_insert _ _
    have e := mem_insert_self i s
    obtain ⟨B,b,y,z,q⟩ := ih (fun j v => square _ (inc v))
      (fun j v k w => com _ (inc v) _ (inc w)) (fun j v => err _ (inc v))
    have h := q (R i) (fun j v => com _ e _ (inc v))
    have p := symm_dist (square _ e) (h.trans (err _ e))
    refine ⟨symmetrize (R i) B,(symm_bound _ _).trans b,?_,?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ B _).trans (add_le_add p y)
    · intro j v
      rcases mem_insert.mp v with rfl|w
      · exact symm_fixed (square _ e) _
      have a := symm_error (com j (inc w) i e) B
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa only [commError,z j w,sub_self,norm_zero] using a)
        (norm_nonneg _)
    intro V r
    exact (symm_error (r i e) B).trans (q _ (fun j w => r _ (inc w)))

end Sketch
end BGT.Gap.Power.Rotations
