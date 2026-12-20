/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalBlockWords
public import PowerGap.LocalPacket

/-! Each commutator recorded on the last list is already a short word in the fine displacement set. -/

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

variable {t : ℕ}

def nearby (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J)
    (C : Finset (Rot E)) (l : ℕ) (δ : ℝ) :=
  (C^l).filter fun X => Motion P b X δ

theorem Actions.nearby (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (one : 1 ∈ C) (sym : C⁻¹ = C)
    (big : 6000001 ≤ t) (len : p ≤ 2^(t^7)) (pos : 1 ≤ p)
    (fine : k+t^7 ≤ 2^(t^2)) (u : U ∈ C)
    (w : W ∈ (localLevel (motionTest P b) (fun i => 16^i) C (t^2))^p) :
    ⁅U,W⁆ ∈ nearby P b C (2^(t^8)) ((2:ℝ)^k)⁻¹ := by
  let Q := localLevel (motionTest P b) (fun i => 16^i) C (t^2)
  have a : Q ⊆ C^(16^(t^2)) := filter_subset _ _
  have y := word_charge a w
  have e := act.word (C := Q) (fun _ x => closed_word sub (a x))
    (b := b) (δ := ((2:ℝ)^(2^(t^2)+1))⁻¹) (fun _ x => (mem_filter.mp x).2) w
  refine mem_filter.mpr ⟨?_,(act.short (sub _ u) (closed_word sub y) e).mono
    (local_packet len fine)⟩
  have h : U ∈ C^1 := by simpa
  have x := pow_subset_pow_right one (show 1 ≤ 16^(t^2)*p from Nat.one_le_iff_ne_zero.mpr (by positivity)) h
  exact pow_subset_pow_right one (local_bracket_length big len pos) (bracket_charge sym x y)

end Sketch
end BGT.Gap.Power.Rotations
