/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramMean

/-! One label for the sampled subspace and a separate label for each exceptional basis direction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

abbrev WalshBits (D : Type) [Fintype D] := Fin (Nat.log 2 (Fintype.card D)+1)

omit [DecidableEq D] in
theorem bits_fit (D : Type) [Fintype D] :
    Fintype.card D < Fintype.card (WalshBits D → Bool) := by
  rw [Fintype.card_fun,Fintype.card_bool,show Fintype.card (WalshBits D) =
    Nat.log 2 (Fintype.card D)+1 from Fintype.card_fin _]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem bits_small (D : Type) [Fintype D] [Nonempty D] :
    Fintype.card (WalshBits D → Bool) ≤ 2*Fintype.card D := by
  rw [Fintype.card_fun,Fintype.card_bool,show Fintype.card (WalshBits D) =
    Nat.log 2 (Fintype.card D)+1 from Fintype.card_fin _,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Fintype.card_pos.ne'))

def GoodTag (q : Finset D) (f : D → L → Bool) :=
  ∀ a b, f a = f b ↔ a=b ∨ a ∈ q ∧ b ∈ q

omit [DecidableEq D] in
theorem some_tag (q : Finset D) : ∃ f : D → WalshBits D → Bool, GoodTag q f := by
  classical
  have z : Fintype.card (Option D) ≤ Fintype.card (WalshBits D → Bool) := by
    rw [Fintype.card_option]
    exact bits_fit D
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le z
  refine ⟨fun i => e (if i ∈ q then none else some i),fun a b => ?_⟩
  rw [e.injective.eq_iff]
  by_cases h : a=b
  · subst b; simp
  by_cases ha : a ∈ q <;> by_cases hb : b ∈ q <;> simp [ha,hb,h]

end Sketch
end BGT.Gap.Power.Rotations
