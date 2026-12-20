/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalMarkAppend

/-! Mark as many blocks as possible and use maximality for every remaining projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ} [DecidableEq J]

def CanMark (P : ∀ i, Rot E → Rot (F' i)) (C : Finset (Rot E)) (l : ℕ)
    (δ ρ : ℝ) (N : ℕ) (b : Finset J) :=
  ∃ S ⊆ C^(l*b.card), PrefixGap P b S δ ρ ∧ N^b.card ≤ S.card

omit [DecidableEq J] in
theorem canMark_empty : CanMark P C l δ ρ N ∅ := by
  refine ⟨{1},by simp,?_,by simp⟩
  intro x hx y hy e
  exact (e ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim

theorem mark_stop (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H) (pos : 0 ≤ ρ)
    (room : 2*(c.card:ℝ)*ρ ≤ δ) (l N : ℕ) :
    ∃ b ⊆ c, CanMark P C l δ ρ N b ∧ ∀ i ∈ c, i ∉ b →
      ∀ T ⊆ nearby P b C l ρ,
        (∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → δ < ud (P i X) (P i Y)) → T.card ≤ N := by
  let a := c.powerset.filter (CanMark P C l δ ρ N)
  have e : a.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),canMark_empty⟩⟩
  obtain ⟨b,h,t⟩ := exists_max_image a Finset.card e
  obtain ⟨u,g⟩ := mem_filter.mp h
  have d := mem_powerset.mp u
  refine ⟨b,d,g,?_⟩
  intro i hi free T w sep
  by_contra! bad
  obtain ⟨S,y,z,x⟩ := g
  have l₁ : T ⊆ C^l := w.trans (filter_subset _ _)
  have l₂ := insert_subset hi d
  have a₀ : 2*((insert i b).card:ℝ)*ρ ≤ δ := by
    refine le_trans ?_ room
    gcongr
  obtain ⟨A,r,p,o⟩ := z.append act (fun _ s => closed_word sub (y s))
    (fun _ s => closed_word sub (l₁ s)) (fun _ s => (mem_filter.mp (w s)).2) free pos sep a₀
  have new : insert i b ∈ a := by
    refine mem_filter.mpr ⟨mem_powerset.mpr l₂,A,?_,p,?_⟩
    · rw [card_insert_of_notMem free,Nat.mul_succ,pow_add]
      exact r.trans (mul_subset_mul y l₁)
    rw [card_insert_of_notMem free,pow_succ,o]
    exact Nat.mul_le_mul x bad.le
  have old := t _ new
  rw [card_insert_of_notMem free] at old
  omega

end Sketch
end BGT.Gap.Power.Rotations
