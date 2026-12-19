/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramRule

/-! The generating function of an array indexed by subsets. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

def weight (β : ℝ) (f : Finset I → ℝ) := ∑ S, β^S.card*f S

def omitOne (i : I) (f : Finset I → ℝ) (S : Finset I) := if i ∈ S then 0 else f S

def mark (i : I) (f : Finset I → ℝ) (B : Finset I) := omitOne i (fun S => f (insert i S)) B

def surplus (f : Finset I → ℝ) (S : Finset I) := if S = ∅ then 0 else f S

omit [DecidableEq I] in
theorem weight_le (p : 0 ≤ β) (h : ∀ S, f S ≤ g S) : weight β f ≤ weight β g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (pow_nonneg p _)

omit [DecidableEq I] in
theorem weight_pos (p : 0 ≤ β) (h : ∀ S, 0 ≤ f S) : 0 ≤ weight β f :=
  sum_nonneg fun S _ => mul_nonneg (pow_nonneg p _) (h S)

omit [DecidableEq I] in
theorem weight_add (β : ℝ) (f g : Finset I → ℝ) :
    weight β (fun S => f S + g S) = weight β f + weight β g := by
  simp only [weight,mul_add,sum_add_distrib]

omit [DecidableEq I] in
theorem weight_mul (β u : ℝ) (f : Finset I → ℝ) :
    weight β (fun S => u * f S) = u * weight β f := by
  simp only [weight,mul_sum,mul_left_comm u]

omit [DecidableEq I] in
theorem weight_sum {Z : Type} [Fintype Z] (β : ℝ) (f : Z → Finset I → ℝ) :
    weight β (fun S => ∑ i, f i S) = ∑ i, weight β (f i) := by
  simp only [weight,mul_sum]
  exact sum_comm

theorem weight_surplus (β : ℝ) (f : Finset I → ℝ) :
    weight β (surplus f) = weight β f - f ∅ := by
  rw [weight,weight,← sum_erase_add _ _ (mem_univ (∅ : Finset I)),
    ← sum_erase_add univ (fun S => β^S.card*f S) (mem_univ (∅ : Finset I))]
  simp only [surplus,ite_true,mul_zero,add_zero,card_empty,pow_zero,one_mul,add_sub_cancel_right]
  exact sum_congr rfl fun S h => by rw [ite_eq_right (mem_erase.mp h).1]

theorem weight_omit (p : 0 ≤ β) (i : I) (h : ∀ S, 0 ≤ f S) :
    weight β (omitOne i f) ≤ weight β f := by
  apply weight_le p
  intro S
  unfold omitOne
  split
  · exact h _
  exact le_rfl

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
