/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.IndexTests

/-! One collection of index tuples suffices simultaneously for all lists of eigenvalues and permutations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {A B : Type} [Fintype A] [Fintype B] {t k N : ℕ}

def width (t : ℕ) := 32*t^4

def Adequate (A : Type) [Fintype A] (p : Fin (8*N) → Fin (width t) → B) : Prop :=
  ∀ (s : Finset B) (a : A → Finset B), 16 * width t * s.card ≤ Fintype.card B →
    (∀ i, Fintype.card B ≤ 32*(a i).card) →
    ∃ U : Finset (Fin (8*N)), 4*N ≤ U.card ∧
      ∀ v ∈ U, (∀ i, p v i ∉ s) ∧ ∀ j, ∃ i, p v i ∈ a j

set_option exponentiation.threshold 25000000

theorem universal [Nonempty B] (big : 6000001 ≤ t)
    (cap : Fintype.card A ≤ t^1100462)
    (size : Fintype.card B * (1+Fintype.card A) ≤ N) :
    ∃ p : Fin (8*N) → Fin (width t) → B, Adequate A p := by
  let C := Finset B × (A → Finset B)
  let ok (c : C) := 16 * width t * c.1.card ≤ Fintype.card B ∧
    ∀ i, Fintype.card B ≤ 32*(c.2 i).card
  let bad (c : C) : Finset (Fin (width t) → B) :=
    if ok c then tests (width t) c.1 c.2 else ∅
  have rate (c : C) : 8 * (bad c).card ≤ Fintype.card (Fin (width t) → B) := by
    by_cases h : ok c
    · rw [show bad c = _ from ite_eq_left h]
      exact tests_small c.1 c.2 (Nat.mul_pos (by decide) (pow_pos (by omega) _))
        h.1 (fun i => sampling_rate big (h.2 i) cap)
    simp [bad,h]
  have sz : Fintype.card C ≤ 2^N := by
    unfold C
    rw [Fintype.card_prod,
      Fintype.card_fun,Fintype.card_finset,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [mul_add,mul_one] at size; exact size)
  obtain ⟨p,hp⟩ := simultaneous bad rate sz
  refine ⟨p,?_⟩
  intro s a tiny large
  let c : C := (s,a)
  have lo := hp c
  let U := (univ.filter fun i => p i ∈ bad c)ᶜ
  refine ⟨U,by unfold U; rw [card_compl,Fintype.card_fin]; exact (show 4*N ≤ 8*N-4*N by omega).trans (Nat.sub_le_sub_left lo _),?_⟩
  intro v hv
  have h : p v ∉ bad c := fun e => mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,e⟩)
  rw [show bad c = tests (width t) s a from ite_eq_left (show ok c from ⟨tiny,large⟩)] at h
  exact ⟨fun i hi => h (mem_union.mpr (Or.inl (visits i hi))),
    fun j => does_hit fun e => h (mem_union.mpr
      (Or.inr (mem_biUnion.mpr ⟨j,mem_univ _,e⟩)))⟩

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
