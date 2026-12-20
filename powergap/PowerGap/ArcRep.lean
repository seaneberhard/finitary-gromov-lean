/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationNets

/-! Choosing one point of a finite set per occurring pair of labels. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y Z : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x y z : E} {law : Law E} {t : ℕ}
  {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {D C : Finset (Rot E)}
  {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000

variable {L : Type} [DecidableEq L]

theorem label_reps {I : Type} [DecidableEq I] [Nonempty I]
    {s : Finset I} (f : I → L) :
    ∃ c ⊆ s, c.card ≤ (s.image f).card ∧ ∀ x ∈ s, ∃ y ∈ c, f y = f x := by
  have u (z : L) : ∃ y : I, z ∈ s.image f → y ∈ s ∧ f y = z := by
    by_cases p : z ∈ s.image f
    · obtain ⟨y,v,h⟩ := mem_image.mp p
      exact ⟨y,fun _ => ⟨v,h⟩⟩
    exact ⟨Classical.arbitrary I,fun w => (p w).elim⟩
  choose g a using u
  refine ⟨(s.image f).image g,?_,card_image_le,fun x hx => ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (a z hz).1
  have e := mem_image_of_mem f hx
  exact ⟨g (f x),mem_image_of_mem g e,(a (f x) e).2⟩

theorem paired_reps {T : Type} [DecidableEq T]
    {s : Finset T} {a₀ : Finset L} (f : T → L) (g : s → ℕ)
    (u : ∀ i ∈ s, f i ∈ a₀) (v : (univ.image g).card ≤ n) :
    ∃ c ⊆ s, c.card ≤ n*a₀.card ∧
      ∀ x : s, ∃ y : s, y.val ∈ c ∧ f y.val = f x.val ∧ g y = g x := by
  by_cases h : Nonempty s
  · let k := fun x : s => (g x,f x.val)
    obtain ⟨b,_,z,j⟩ := label_reps (s := univ) k
    have t : univ.image k ⊆ (univ.image g) ×ˢ a₀ := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_image_of_mem g hx,u x.val x.property⟩
    have r := (card_le_card t).trans ((card_product _ _).le.trans (Nat.mul_le_mul_right _ v))
    refine ⟨b.image Subtype.val,?_,card_image_le.trans (z.trans r),fun x => ?_⟩
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact x.property
    obtain ⟨y,hy,p⟩ := j x (mem_univ _)
    exact ⟨y,mem_image_of_mem _ hy,congrArg Prod.snd p,congrArg Prod.fst p⟩
  exact ⟨∅,empty_subset _,by simp,fun x => (h ⟨x⟩).elim⟩

end Sketch
end BGT.Gap.Power.Rotations
