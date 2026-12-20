/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalMarkPrefix

/-! All choices on a newly marked block give distinct products, with the same bound on future losses. -/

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

theorem PrefixGap.append (gap : PrefixGap P b S δ ρ) (act : Actions H P)
    (hs : ∀ X ∈ S, X ∈ H) (ht : ∀ X ∈ T, X ∈ H)
    (tail : ∀ X ∈ T, Motion P b X ρ) (free : i ∉ b) (pos : 0 ≤ ρ)
    (sep : ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → δ < ud (P i X) (P i Y))
    (room : 2*((insert i b).card:ℝ)*ρ ≤ δ) :
    ∃ A ⊆ S*T, PrefixGap P (insert i b) A δ ρ ∧ A.card = S.card*T.card := by
  let f := fun z : Rot E × Rot E => z.1*z.2
  have test (z) (x : z ∈ S ×ˢ T) (w) (y : w ∈ S ×ˢ T) (e : z ≠ w) :
      ∃ j ∈ insert i b, δ < ud (P j (f z)) (P j (f w)) + 2*((insert i b).card:ℝ)*ρ := by
    obtain ⟨U,X⟩ := z
    obtain ⟨V,Y⟩ := w
    obtain ⟨u,a⟩ := mem_product.mp x
    obtain ⟨v,d⟩ := mem_product.mp y
    change U ∈ S at u
    change V ∈ S at v
    change X ∈ T at a
    change Y ∈ T at d
    by_cases q : U = V
    · subst V
      refine ⟨i,mem_insert_self _ _,?_⟩
      dsimp only [f]
      rw [act.mul i (hs _ u) (ht _ a),act.mul i (hs _ u) (ht _ d),ud.left]
      exact (sep _ a _ d (fun t => e (by rw [t]))).trans_le (le_add_of_nonneg_right
        (by positivity))
    exact gap.shift act u v q (hs _ u) (hs _ v) (ht _ a) (ht _ d) (tail _ a) (tail _ d) free
  refine ⟨(S ×ˢ T).image f,?_,?_,?_⟩
  · intro X x
    obtain ⟨z,h,rfl⟩ := mem_image.mp x
    exact mul_mem_mul (mem_product.mp h).1 (mem_product.mp h).2
  · intro U u V v e
    obtain ⟨z,h,rfl⟩ := mem_image.mp u
    obtain ⟨w,k,rfl⟩ := mem_image.mp v
    exact test _ h _ k (fun a => e (congrArg f a))
  rw [card_image_of_injOn,card_product]
  intro z x w y g
  by_contra e
  obtain ⟨j,_,a⟩ := test _ x _ y e
  rw [g,ud,sub_self,norm_zero,zero_add] at a
  exact a.not_ge room

end Sketch
end BGT.Gap.Power.Rotations
