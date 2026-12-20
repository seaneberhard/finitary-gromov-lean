/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalMarkPrice

/-! Simultaneously record the projections on all marked summands, paying the current coarse cost only. -/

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
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}
variable {S T : Finset (Rot E)} {M N : ℕ}

def Cluster (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (S : Finset (Rot E)) (δ : ℝ) :=
  ∀ i ∈ b, ∀ X ∈ S, ∀ Y ∈ S, ud (P i X) (P i Y) ≤ δ

theorem Shadow.cell (sh : Shadow P i S δ N) (d : T ⊆ S) (ne : T.Nonempty) :
    ∃ A, Shrink T A N ∧ ∀ X ∈ A, ∀ Y ∈ A, ud (P i X) (P i Y) ≤ δ+δ := by
  obtain ⟨K,k,z⟩ := sh
  obtain ⟨A,u,U,_,f⟩ := large_record ne
    (p := fun X V => ud (P i X) V ≤ δ) (fun _ x => z _ (d x))
  refine ⟨A,⟨u.1,u.2.1,u.2.2.trans (Nat.mul_le_mul_right _ k)⟩,?_⟩
  intro X x Y y
  exact (ud.tri _ U _).trans (add_le_add (f _ x) ((ud.symm _ _).trans_le (f _ y)))

theorem cluster_many (ne : S.Nonempty) (sh : ∀ i ∈ b, Shadow P i S δ N) :
    ∃ A, Shrink S A (N^b.card) ∧ Cluster P b A (δ+δ) := by
  induction b using Finset.induction_on with
  | empty => exact ⟨S,⟨Subset.rfl,ne,by simp⟩,by simp [Cluster]⟩
  | @insert i b free ih =>
    obtain ⟨A,u,w⟩ := ih (fun _ h => sh _ (mem_insert_of_mem h))
    obtain ⟨B,v,h⟩ := (sh _ (mem_insert_self i b)).cell u.1 u.2.1
    rw [card_insert_of_notMem free,pow_succ]
    refine ⟨B,u.trans v,?_⟩
    intro j e X x Y y
    rcases mem_insert.mp e with rfl|e
    · exact h _ x _ y
    exact w _ e _ (v.1 x) _ (v.1 y)

theorem Cluster.motion (w : Cluster P b S δ) (act : Actions H P)
    (sub : ∀ X ∈ S, X ∈ H) (x : X ∈ S) (y : Y ∈ S) : Motion P b (X⁻¹*Y) δ := by
  intro i h
  rw [act.mul i (H.inv_mem (sub _ x)) (sub _ y),act.inv i (sub _ x),ud.unit_rel]
  exact w _ h _ x _ y

end Sketch
end BGT.Gap.Power.Rotations
