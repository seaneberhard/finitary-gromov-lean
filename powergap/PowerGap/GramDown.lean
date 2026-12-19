/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramWeight

/-! Weighted deletion of one index and the corresponding sum over vacant indices. -/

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

def down (u : I → Finset I → ℝ) (S : Finset I) := ∑ i ∈ S, u i (S.erase i)

def up (u : I → Finset I → ℝ) (B : Finset I) := ∑ i ∈ Bᶜ, u i B

theorem delete_weight (β : ℝ) (i : I) (f : Finset I → ℝ) :
    weight β (fun S => if i ∈ S then f (S.erase i) else 0) = β*weight β (omitOne i f) := by
  have h (s : Finset I) : omitOne i f s = if i ∉ s then f s else 0 := by
    simp only [omitOne,ite_not]
  simp only [weight,h,mul_ite,mul_zero,mul_sum,← sum_filter]
  refine sum_bij (fun S _ => S.erase i) (fun S _ => mem_filter.mpr
    ⟨mem_univ _,notMem_erase _ _⟩) ?_ ?_ ?_
  · intro S hS B hB e
    rw [← insert_erase (mem_filter.mp hS).2,e,insert_erase (mem_filter.mp hB).2]
  · intro B hB
    exact ⟨insert i B,mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩,
      erase_insert (mem_filter.mp hB).2⟩
  intro S hS
  have x := congrArg Finset.card (insert_erase (mem_filter.mp hS).2)
  rw [card_insert_of_notMem (notMem_erase _ _)] at x
  rw [← x,pow_succ']
  ring

theorem down_weight (β : ℝ) (u : I → Finset I → ℝ) :
    weight β (down u) = β*weight β (up u) := by
  have a : down u = fun S => ∑ i, if i ∈ S then u i (S.erase i) else 0 := by
    funext S
    simp [down]
  have b : up u = fun B => ∑ i, omitOne i (u i) B := by
    funext B
    have h (i) : omitOne i (u i) B = if i ∈ Bᶜ then u i B else 0 := by
      simp only [omitOne,mem_compl,ite_not]
    simp only [up,h,← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [a,b,weight_sum β (fun i S => if i ∈ S then u i (S.erase i) else 0),
    weight_sum β (fun i => omitOne i (u i)),mul_sum]
  exact sum_congr rfl fun i _ => delete_weight β i (u i)

theorem down_const (p : 0 ≤ β) (h : ∀ S, 0 ≤ f S) :
    weight β (down (fun _ => f)) ≤ β*((Fintype.card I:ℝ)*weight β f) := by
  rw [down_weight,← weight_mul β (Fintype.card I) f]
  apply mul_le_mul_of_nonneg_left _ p
  apply weight_le p
  intro S
  simp only [up,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (h _)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
