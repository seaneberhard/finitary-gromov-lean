/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChoice

/-! A maximal operator packing and a largest cell for any finite collection of records. -/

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


variable {I J : Type} {s : Finset I} {c : Finset J}

def UDSeparated (D : Finset (Rot E)) (δ : ℝ) :=
  ∀ U ∈ D, ∀ V ∈ D, U ≠ V → δ < ud U V

def UDMesh (D K : Finset (Rot E)) (δ : ℝ) :=
  ∀ U ∈ D, ∃ V ∈ K, ud U V ≤ δ

theorem ud.net (D : Finset (Rot E)) (pos : 0 ≤ δ) :
    ∃ K ⊆ D, UDSeparated K δ ∧ UDMesh D K δ :=
  net_exists D (fun U => op U) pos

theorem large_record (ne : s.Nonempty) {p : I → J → Prop}
    (test : ∀ i ∈ s, ∃ z ∈ c, p i z) :
    ∃ b, Shrink s b c.card ∧ ∃ z ∈ c, ∀ i ∈ b, p i z := by
  have : Nonempty J := by obtain ⟨i,h⟩ := ne; obtain ⟨z,_⟩ := test _ h; exact ⟨z⟩
  choose! f into ok using test
  let a := fun k => s.filter (fun i => f i = k)
  obtain ⟨k,hk,top⟩ := exists_max_image (s.image f) (fun k => (a k).card) (ne.image f)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  refine ⟨a (f i),⟨filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩,?_⟩,f i,into _ hi,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (card_le_card (image_subset_iff.mpr into)))
    rw [card_eq_sum_card_fiberwise (show ∀ x ∈ s, f x ∈ s.image f from
      fun x hx => mem_image_of_mem f hx)]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum top
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact ok _ (mem_filter.mp hx).1

end Sketch
end BGT.Gap.Power.Rotations
