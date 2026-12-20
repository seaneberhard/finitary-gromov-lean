/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalNet

/-! A fine operator packing gives a coarse packing as soon as each coarse cell has few fine records. -/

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
variable {S T : Finset (Rot E)} {M N : ℕ}

def FineCells (C : Finset (Rot E)) (ε δ : ℝ) (N : ℕ) :=
  ∀ A ⊆ C, UDSeparated A ε → ∀ X ∈ A, (∀ Y ∈ A, ud Y X ≤ δ+δ) → A.card ≤ N

omit [DecidableEq (Rot E)] in
theorem FineCells.bridge (pay : FineCells C ε δ N) (pos : 0 ≤ δ)
    (ne : S.Nonempty) (sub : S ⊆ C) (sep : UDSeparated S ε) :
    ∃ A ⊆ S, UDSeparated A δ ∧ S.card ≤ A.card*N := by
  obtain ⟨A,a,g,h⟩ := ud.net S pos
  refine ⟨A,a,g,?_⟩
  obtain ⟨T,w,X,_,v⟩ := large_record ne (p := fun i j => ud i j ≤ δ) h
  refine w.2.2.trans (Nat.mul_le_mul_left _ ?_)
  obtain ⟨Y,y⟩ := w.2.1
  apply pay _ (w.1.trans sub) (fun _ u _ d e => sep _ (w.1 u) _ (w.1 d) e) _ y
  intro Z z
  exact (ud.tri _ X _).trans (add_le_add (v _ z) ((ud.symm _ _).trans_le (v _ y)))

omit [DecidableEq (Rot E)] in
theorem FineCells.raise (pay : FineCells C ε δ (2^N)) (pos : 0 ≤ δ)
    (inside : S ⊆ C) (sep : UDSeparated S ε)
    (big : 4 ≤ m) (base : N ≤ l) (many : 2^(m*l) < S.card) :
    ∃ A ⊆ S, UDSeparated A δ ∧ 2^(m/2*l) ≤ A.card := by
  obtain ⟨A,a,g,h⟩ := pay.bridge pos (card_pos.mp ((by positivity : 0 < 2^(m*l)).trans many))
    inside sep
  refine ⟨A,a,g,Nat.le_of_mul_le_mul_right (le_trans ?_ (many.le.trans h)) (by positivity)⟩
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have t := Nat.mul_le_mul_right l (by omega : m/2+1 ≤ m)
  rw [Nat.add_mul,one_mul] at t
  omega

end Sketch
end BGT.Gap.Power.Rotations
