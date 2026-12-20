/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkLift
public import PowerGap.RankPacking

/-! Use the inductive packing theorem on one restriction with a fine cover of products. -/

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

variable [∀ i, FiniteDimensional ℝ (F' i)]

theorem chunk_coarse (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (ih : CoveredProducts p n M N) (dim : finrank ℝ (F' i) ≤ n)
    (fine : δ ≤ ((p:ℝ)^100)⁻¹)
    (sh : Shadow P i ((symmetric C)^p) δ (2^N)) :
    Shadow P i C (1/2000) M := by
  obtain ⟨W,u,v,g⟩ := ud.net (C.image (P i)) (by norm_num : (0:ℝ) ≤ 1/2000)
  obtain ⟨B,a,d⟩ := sh
  refine ⟨W,?_,fun X x => g _ (mem_image_of_mem _ x)⟩
  refine (ih W (B.image op) dim (card_image_le.trans a) v ?_).le
  intro Z z
  obtain ⟨U,h,rfl⟩ := act.lift_word sub u z
  obtain ⟨V,y,q⟩ := d U h
  exact ⟨_,mem_image_of_mem _ y,q.trans fine⟩

theorem sym_subset (one : 1 ∈ C) (sym : C⁻¹ = C) (inside : S ⊆ C^l) :
    symmetric S ⊆ C^l := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact one_mem_pow one
  rcases mem_union.mp x with z|z
  · exact inside z
  obtain ⟨U,u,rfl⟩ := Finset.mem_inv.mp z
  exact sym_word_inv sym (inside u)

end Sketch
end BGT.Gap.Power.Rotations
