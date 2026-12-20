/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationDistance

/-! Finite separated nets at normalized Hilbert-Schmidt resolution. The centers also belong to the family, so that they can be used in word and conjugation bounds. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

variable {a b c D : Finset (Rot E)} {m q l : ℕ}

def Apart (a : Finset (Rot E)) (r : ℝ) : Prop :=
  ∀ U ∈ a, ∀ V ∈ a, U ≠ V → r < separation U V

structure Net (a : Finset (Rot E)) (r : ℝ) (b : Finset (Rot E)) : Prop where
  subset : b ⊆ a
  apart : Apart b r
  covers : ∀ U ∈ a, ∃ V ∈ b, separation U V ≤ r

theorem rot_net (a : Finset (Rot E)) (p : 0 ≤ r) : ∃ b, Net a r b := by
  obtain ⟨b,k,g,w⟩ := net_exists a point p
  exact ⟨b,k,g,w⟩

theorem Net.nonempty (h : Net a r b) (ne : a.Nonempty) : b.Nonempty := by
  obtain ⟨U,u⟩ := ne
  obtain ⟨V,v,_⟩ := h.covers U u
  exact ⟨V,v⟩

theorem Net.assign (h : Net a r b) :
    ∃ f : Rot E → Rot E, ∀ U ∈ a, f U ∈ b ∧ separation U (f U) ≤ r := by
  have w (U : Rot E) : ∃ V, U ∈ a → V ∈ b ∧ separation U V ≤ r := by
    classical
    by_cases u : U ∈ a
    · obtain ⟨V,v,g⟩ := h.covers U u
      exact ⟨V,fun _ => ⟨v,g⟩⟩
    exact ⟨U,fun k => (u k).elim⟩
  exact Classical.axiomOfChoice w

theorem Apart.restrict (h : Apart a r) (s : b ⊆ a) : Apart b r :=
  fun U u V v => h U (s u) V (s v)

theorem Apart.image [DecidableEq (Rot E)] {I : Type} {s : Finset I} {f : I → Rot E}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < separation (f i) (f j)) :
    Apart (s.image f) r := by
  intro U u V v ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp u
  obtain ⟨j,hj,rfl⟩ := mem_image.mp v
  exact h i hi j hj (fun e => ne (congrArg f e))

theorem Apart.card_image [DecidableEq (Rot E)] {I : Type} {s : Finset I} {f : I → Rot E}
    (p : 0 ≤ r) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r < separation (f i) (f j)) :
    (s.image f).card = s.card := by
  apply card_image_of_injOn
  intro i hi j hj e
  by_contra ne
  have a := h i hi j hj ne
  rw [e,separation,sub_self,norm_zero] at a
  exact p.not_gt a

theorem Apart.mono (h : Apart a r) (e : δ ≤ r) : Apart a δ :=
  fun U u V v ne => e.trans_lt (h U u V v ne)

theorem Apart.right (h : Apart a r) (W : Rot E) :
    ∀ U ∈ a, ∀ V ∈ a, U ≠ V → r < separation (U*W) (V*W) := by
  intro U u V v ne
  rw [separation_right]
  exact h U u V v ne

end Sketch
end BGT.Gap.Power.Rotations
