/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalMarkStop
public import PowerGap.LocalNet

/-! Charge every marked block to a single packing of full products. Every unmarked block has a fine net. -/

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

def Shadow (P : ∀ i, Rot E → Rot (F' i)) (i : J) (S : Finset (Rot E))
    (δ : ℝ) (N : ℕ) :=
  ∃ T : Finset (Rot (F' i)), T.card ≤ N ∧ ∀ X ∈ S, ∃ U ∈ T, ud (P i X) U ≤ δ

omit [DecidableEq (Rot E)] [DecidableEq J] in
theorem shadow_net (pos : 0 ≤ δ)
    (bound : ∀ T ⊆ S, (∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → δ < ud (P i X) (P i Y)) →
      T.card ≤ N) :
    Shadow P i S δ N := by
  obtain ⟨T,u,a,y⟩ := net_exists S (fun X => op (P i X)) pos
  refine ⟨T.image (P i),card_image_le.trans (bound _ u a),?_⟩
  intro X v
  obtain ⟨Y,h,d⟩ := y X v
  exact ⟨_,mem_image_of_mem _ h,d⟩

omit [DecidableEq (Rot E)] [DecidableEq J] in
theorem PrefixGap.far (gap : PrefixGap P b S δ ρ) (sub : ∀ X ∈ S, X ∈ H)
    (norm : ∀ i ∈ b, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (room : ε + 2*(b.card:ℝ)*ρ ≤ δ) :
    UDSeparated S ε := by
  intro U u V v ne
  obtain ⟨i,w,h⟩ := gap U u V v ne
  exact lt_of_lt_of_le (lt_of_add_lt_add_right (room.trans_lt h)) (norm i w U (sub U u) V (sub V v))

theorem mark_price (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H) (one : 1 ∈ C)
    (norm : ∀ i ∈ c, ∀ U ∈ H, ∀ V ∈ H, ud (P i U) (P i V) ≤ ud U V)
    (pos : 0 ≤ ρ) (non : 0 ≤ ε) (room : ε + 2*(c.card:ℝ)*ρ ≤ δ)
    (bound : ∀ S ⊆ C^(l*c.card), UDSeparated S ε → S.card ≤ M) (N : ℕ) :
    ∃ b ⊆ c, N^b.card ≤ M ∧ ∀ i ∈ c, i ∉ b → Shadow P i (nearby P b C l ρ) δ N := by
  have u : 2*(c.card:ℝ)*ρ ≤ δ := (le_add_of_nonneg_left non).trans room
  obtain ⟨b,v,⟨S,y,z,x⟩,p⟩ := mark_stop act sub pos u l N
  refine ⟨b,v,x.trans (bound _ (y.trans (pow_subset_pow_right one
    (Nat.mul_le_mul_left _ (card_le_card v)))) ?_),fun i hi e =>
      shadow_net ((by positivity : 0 ≤ 2*(c.card:ℝ)*ρ).trans u) (p i hi e)⟩
  exact z.far (fun _ a => closed_word sub (y a)) (fun i h => norm i (v h)) (by
    refine le_trans ?_ room
    gcongr)

end Sketch
end BGT.Gap.Power.Rotations
