/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.KernelBudget

/-! Balanced binary union of the lists of summands. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical commutatorElement
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V X Y W : Rot E} {r p j m l k n N : ℕ} {δ ε η σ : ℝ}
  [DecidableEq (Rot E)] {A B C S T D : Finset (Rot E)}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
  {w h d M : ℕ}


variable [Nontrivial E] [DecidableEq J]

theorem KernelBudget.tree (v : KernelBudget C S l w N η)
    (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (err : 0 ≤ σ) (rp : 1 ≤ r)
    (leaf : ∀ a ⊆ b, a.card ≤ 1 → Gather P a C r σ η N)
    (count : b.card ≤ 2^h) (time : r*(w*w)^h ≤ l) :
    Gather P b C (r*(w*w)^h) (((w:ℝ)*w)^h*σ) η N := by
  induction h generalizing b with
  | zero =>
    rw [pow_zero] at count
    simpa only [pow_zero,mul_one,one_mul] using leaf _ (Subset.refl _) count
  | succ h ih =>
    obtain ⟨a,ab,ac⟩ := exists_subset_card_eq (min_le_right (2^h) b.card)
    have u : a.card ≤ 2^h := ac.le.trans (min_le_left _ _)
    have z : (b \ a).card ≤ 2^h := by
      rw [card_sdiff_of_subset ab,ac]
      rw [pow_succ] at count
      omega
    have le := v.enough
    have inc : 1 ≤ w := by omega
    have pos : 1 ≤ r*(w*w)^h :=
      Nat.succ_le_of_lt (by positivity)
    rw [pow_succ,← mul_assoc r,← mul_assoc] at time
    have w₀ : r*(w*w)^h ≤ l := by
      exact le_trans (Nat.le_mul_of_pos_right _ inc)
        (le_trans (Nat.le_mul_of_pos_right _ inc) time)
    have left := ih (fun x y => leaf x (y.trans ab)) u w₀
    have right := ih (fun x y => leaf x (y.trans sdiff_subset)) z w₀
    have pair := v.step act sub (by positivity) pos time left right
    have eq : a ∪ (b \ a) = b := by
      ext j
      simp only [Finset.mem_union,Finset.mem_sdiff]
      exact ⟨fun x => x.elim (fun a' => ab a') And.left,fun x =>
        or_iff_not_imp_left.mpr fun y => ⟨x,y⟩⟩
    rw [eq] at pair
    rw [pow_succ,pow_succ ((w:ℝ)*w),← mul_assoc r,← mul_assoc]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using pair

end Sketch
end BGT.Gap.Power.Rotations
