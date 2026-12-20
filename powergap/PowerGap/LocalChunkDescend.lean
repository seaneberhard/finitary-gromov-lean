/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkCoarse

/-! A small-displacement alphabet has the improved coarse cost on all summands, including the marked ones. -/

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

theorem nearby_powers (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (inside : T ⊆ nearby P b C r σ)
    (pos : 0 ≤ σ) (time : r*p ≤ l) (slack : (p:ℝ)*σ ≤ ρ) :
    (symmetric T)^p ⊆ nearby P b C l ρ := by
  have u : T ⊆ C^r := inside.trans (filter_subset _ _)
  have d := sym_small act (fun _ x => closed_word sub (u x))
    pos (b := b) (fun _ x => (mem_filter.mp (inside x)).2)
  intro X x
  exact mem_filter.mpr ⟨pow_subset_pow_right one time (word_charge (sym_subset one sym u) x),
    (act.word (sym_in (fun _ v => closed_word sub (u v))) d x).mono slack⟩

omit [DecidableEq (Rot E)] in
theorem Shadow.sub (sh : Shadow P i S δ N) (d : T ⊆ S) : Shadow P i T δ N := by
  obtain ⟨A,a,v⟩ := sh
  exact ⟨A,a,fun _ x => v _ (d x)⟩

variable [∀ i, FiniteDimensional ℝ (F' i)]

theorem chunk_descend (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C) (inside : T ⊆ nearby P b C r σ)
    (pos : 0 ≤ σ) (time : r*p ≤ l) (slack : (p:ℝ)*σ ≤ ρ) (small : σ ≤ 1/2000)
    (ih : CoveredProducts p n M N) (dim : ∀ i ∈ c, finrank ℝ (F' i) ≤ n)
    (fine : δ ≤ ((p:ℝ)^100)⁻¹) (mp : 1 ≤ M)
    (mesh : ∀ i ∈ c, i ∉ b → Shadow P i (nearby P b C l ρ) δ (2^N)) :
    ∀ i ∈ c, Shadow P i T (1/2000) M := by
  intro i h
  by_cases w : i ∈ b
  · refine ⟨{1},by simpa,fun X x => ⟨1,mem_singleton_self _,?_⟩⟩
    exact ((mem_filter.mp (inside x)).2 _ w).trans small
  have a : T ⊆ C^r := inside.trans (filter_subset _ _)
  exact chunk_coarse act (fun _ v => closed_word sub (a v)) ih (dim _ h) fine
    ((mesh _ h w).sub (nearby_powers act sub one sym inside pos time slack))

end Sketch
end BGT.Gap.Power.Rotations
