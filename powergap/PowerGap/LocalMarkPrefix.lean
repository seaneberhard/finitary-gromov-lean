/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalBlockLast

/-! Retain a record that distinguishes every pair of prefixes after multiplying on the right. -/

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

def PrefixGap (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (S : Finset (Rot E))
    (δ ρ : ℝ) :=
  ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∃ i ∈ b,
    δ < ud (P i U) (P i V) + 2*(b.card:ℝ)*ρ

omit [DecidableEq (Rot E)] [DecidableEq J] in
theorem ud.tail (U V X Y : Rot E) :
    ud U V ≤ ud X 1 + ud (U*X) (V*Y) + ud Y 1 := by
  have a : ud U (U*X) = ud X 1 := by
    rw [ud.symm]
    simpa using ud.left U X 1
  have b : ud (V*Y) V = ud Y 1 := by simpa using ud.left V Y 1
  rw [← a,← b,add_assoc]
  exact (ud.tri U (U*X) V).trans (add_le_add le_rfl (ud.tri (U*X) (V*Y) V))

omit [DecidableEq (Rot E)] in
theorem PrefixGap.shift (gap : PrefixGap P b S δ ρ) (act : Actions H P)
    (u : U ∈ S) (v : V ∈ S) (ne : U ≠ V) (hu : U ∈ H) (hv : V ∈ H)
    (hx : X ∈ H) (hy : Y ∈ H) (a : Motion P b X ρ) (d : Motion P b Y ρ)
    (free : i ∉ b) :
    ∃ j ∈ insert i b, δ < ud (P j (U*X)) (P j (V*Y)) + 2*((insert i b).card:ℝ)*ρ := by
  obtain ⟨j,z,g⟩ := gap U u V v ne
  refine ⟨j,mem_insert_of_mem z,?_⟩
  rw [act.mul j hu hx,act.mul j hv hy,card_insert_of_notMem free,Nat.cast_succ]
  linarith only [g,a _ z,d _ z,ud.tail (P j U) (P j V) (P j X) (P j Y)]

end Sketch
end BGT.Gap.Power.Rotations
