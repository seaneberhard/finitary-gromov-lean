/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkCell
public import PowerGap.LocalNet

/-! Detect an oversized projected cell from a separated family with simultaneous coarse records. -/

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

variable {u : ℕ}

omit [DecidableEq (Rot E)] in
theorem cluster_cap (inside : T ⊆ C) (sep : UDSeparated T δ)
    (cover : ∀ i ∈ c, Shadow P i T (1/2000) (2^N))
    (many : 2^M ≤ T.card^u) (up : 0 < u)
    (price : (N*c.card+r)*u < M) :
    ∃ A ⊆ C, UDSeparated A δ ∧ Cluster P c A (1/2000+1/2000) ∧ 2^r < A.card := by
  have ne : T.Nonempty := by
    by_contra! e
    rw [e,card_empty,zero_pow up.ne'] at many
    exact (by positivity : 0 < 2^M).not_ge many
  obtain ⟨A,h,w⟩ := cluster_many ne cover
  refine ⟨A,h.1.trans inside,fun _ x _ y e => sep _ (h.1 x) _ (h.1 y) e,w,?_⟩
  by_contra! bad
  have g := many.trans (Nat.pow_le_pow_left
    (h.2.2.trans (Nat.mul_le_mul_left _ bad)) u)
  rw [← pow_mul,← pow_add,← pow_mul] at g
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) price).not_ge g

end Sketch
end BGT.Gap.Power.Rotations
