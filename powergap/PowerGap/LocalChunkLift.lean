/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalMarkPrice

/-! Lift every word in a restricted alphabet to a word of the same length. -/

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

theorem sym_in (sub : ∀ X ∈ C, X ∈ H) : ∀ X ∈ symmetric C, X ∈ H := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact H.one_mem
  rcases mem_union.mp x with z|z
  · exact sub _ z
  obtain ⟨U,u,rfl⟩ := Finset.mem_inv.mp z
  exact H.inv_mem (sub _ u)

theorem sym_small (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H) (pos : 0 ≤ δ)
    (each : ∀ X ∈ C, Motion P b X δ) : ∀ X ∈ symmetric C, Motion P b X δ := by
  intro X x
  rcases mem_insert.mp x with rfl|x
  · exact act.zero pos
  rcases mem_union.mp x with z|z
  · exact each _ z
  obtain ⟨U,u,rfl⟩ := Finset.mem_inv.mp z
  intro i h
  rw [act.inv i (sub _ u)]
  simpa only [inv_one] using (ud.inv (P i U) 1).trans_le (each _ u i h)

variable [DecidableEq (Rot (F' i))] {A' : Finset (Rot (F' i))} {X' : Rot (F' i)}

theorem Actions.lift_one (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (le : A' ⊆ C.image (P i)) (x : X' ∈ symmetric A') :
    ∃ X ∈ symmetric C, P i X = X' := by
  rcases mem_insert.mp x with rfl|x
  · exact ⟨1,mem_insert_self _ _,act.unit _⟩
  rcases mem_union.mp x with z|z
  · obtain ⟨U,u,rfl⟩ := mem_image.mp (le z)
    exact ⟨U,mem_insert_of_mem (mem_union_left _ u),rfl⟩
  obtain ⟨V,v,rfl⟩ := Finset.mem_inv.mp z
  obtain ⟨U,u,rfl⟩ := mem_image.mp (le v)
  exact ⟨U⁻¹,mem_insert_of_mem (mem_union_right _ (Finset.mem_inv.mpr ⟨_,u,rfl⟩)),
    act.inv i (sub _ u)⟩

theorem Actions.lift_word (act : Actions H P) (sub : ∀ X ∈ C, X ∈ H)
    (le : A' ⊆ C.image (P i)) (x : X' ∈ (symmetric A')^p) :
    ∃ X ∈ (symmetric C)^p, P i X = X' := by
  induction p generalizing X' with
  | zero =>
    rw [pow_zero,Finset.mem_one] at x
    exact ⟨1,by simp,(act.unit i).trans x.symm⟩
  | succ p ih =>
    rw [pow_succ] at x
    obtain ⟨A,u,B,v,rfl⟩ := mem_mul.mp x
    obtain ⟨U,h,rfl⟩ := ih u
    obtain ⟨V,g,rfl⟩ := act.lift_one sub le v
    exact ⟨U*V,by rw [pow_succ];exact mul_mem_mul h g,
      act.mul i (closed_word (sym_in sub) h) (sym_in sub _ g)⟩

end Sketch
end BGT.Gap.Power.Rotations
