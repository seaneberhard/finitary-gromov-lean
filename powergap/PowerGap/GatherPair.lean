/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeCommutators
public import PowerGap.LocalChunkLocalize

/-! A pair of approximate kernels gives words close on the union of their indices. -/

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

def Gather (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (C : Finset (Rot E))
    (r : ℕ) (σ η : ℝ) (N : ℕ) :=
  ∃ A ⊆ nearby P b C r σ, UDSeparated A η ∧ N < A.card

omit [FiniteDimensional ℝ E]
theorem Gather.mono (v : Gather P b C r σ η N) (one : 1 ∈ C)
    (sub : c ⊆ b) (le : r ≤ l) (s : σ ≤ δ) :
    Gather P c C l δ η N := by
  obtain ⟨A,a,u,z⟩ := v
  refine ⟨A,?_,u,z⟩
  intro X x
  obtain ⟨inC,q⟩ := mem_filter.mp (a x)
  exact mem_filter.mpr ⟨pow_subset_pow_right one le inC,fun _ i => (q _ (sub i)).trans s⟩

omit [DecidableEq (Rot E)] in
theorem Motion.pair [DecidableEq J] (act : Actions H P) (x : X ∈ H) (y : Y ∈ H)
    (a : Motion P b X σ) (z : Motion P c Y σ) :
    Motion P (b ∪ c) ⁅Y,X⁆ (σ+σ) := by
  intro i v
  rcases mem_union.mp v with u|u
  · exact act.short y x a _ u
  rw [act.bracket i y x,ce.comm,ce.symm,← ce.comm,← act.bracket i x y]
  exact act.short x y z _ u

theorem near_pair [DecidableEq J] (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (pos : 0 ≤ σ)
    (hp : 1 ≤ p) (len : 4*p ≤ w)
    (a : A ⊆ nearby P b C r σ) (x : X ∈ (insert 1 A)^p)
    (y : Y ∈ nearby P c C r σ) :
    ⁅Y,X⁆ ∈ nearby P (b ∪ c) C (r*w) (w*σ) := by
  have t : insert 1 A ⊆ nearby P b C r σ :=
    insert_subset (mem_filter.mpr ⟨one_mem_pow one,act.zero pos⟩) a
  have u : insert 1 A ⊆ C^r := t.trans (filter_subset _ _)
  have xp := word_charge u x
  obtain ⟨yp,f⟩ := mem_filter.mp y
  have g := act.word (fun _ h => closed_word sub (u h)) (fun _ h => (mem_filter.mp (t h)).2) x
  refine mem_filter.mpr ⟨?_,?_⟩
  · rw [commutatorElement_def]
    refine pow_subset_pow_right one ?_ (sym_word_mul (sym_word_mul (sym_word_mul yp xp)
      (sym_word_inv sym yp)) (sym_word_inv sym xp))
    have m := Nat.mul_le_mul_left r len
    have d : r ≤ r*p := by simpa using Nat.mul_le_mul_left r hp
    rw [show r*(4*p)=4*(r*p) by ring] at m
    omega
  · have h : σ ≤ p*σ := le_mul_of_one_le_left pos (by exact_mod_cast hp)
    refine (Motion.pair act (closed_word sub xp) (closed_word sub yp) g (f.mono h)).mono ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : p+p ≤ w)) pos

end Sketch
end BGT.Gap.Power.Rotations
