/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalBlockActions
public import PowerGap.LocalQuadratic

/-! Displacement on a union of summands, including the empty union. -/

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
omit [DecidableEq (Rot E)] [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

variable {J : Type} {F' : J → Type}
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℝ (F' i)]
  {H : Subgroup (Rot E)} {P : ∀ i, Rot E → Rot (F' i)} {b c : Finset J} {i : J}

def Motion (P : ∀ i, Rot E → Rot (F' i)) (b : Finset J) (X : Rot E) (δ : ℝ) :=
  ∀ i ∈ b, ud (P i X) 1 ≤ δ

theorem Motion.mono (v : Motion P b X δ) (a : δ ≤ ε) : Motion P b X ε :=
  fun _ i => (v _ i).trans a

theorem Actions.zero (act : Actions H P) (pos : 0 ≤ δ) : Motion P b 1 δ := by
  intro i _
  simpa [act.unit,ud] using pos

theorem Actions.sum (act : Actions H P) (x : X ∈ H) (y : Y ∈ H)
    (a : Motion P b X δ) (z : Motion P b Y ε) : Motion P b (X*Y) (δ+ε) := by
  intro i v
  rw [act.mul i x y]
  exact (ud.unit_mul _ _).trans (add_le_add (a i v) (z i v))

theorem Actions.invariant (act : Actions H P) (u : U ∈ H) (x : X ∈ H)
    (v : Motion P b X δ) : Motion P b (U*X*U⁻¹) δ := by
  intro i h
  rw [act.conj i u x,ud.unit_conj]
  exact v i h

theorem Actions.quad (act : Actions H P) (x : X ∈ H) (y : Y ∈ H)
    (a : Motion P b X δ) (z : Motion P b Y ε) : Motion P b ⁅X,Y⁆ (2*δ*ε) := by
  intro i v
  rw [act.bracket i x y]
  exact (ud.quad _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (a i v) (by norm_num))
    (z i v) (ud.nonneg _ _) (mul_nonneg (by norm_num) ((ud.nonneg _ _).trans (a i v))))

theorem Actions.short (act : Actions H P) (x : X ∈ H) (y : Y ∈ H)
    (z : Motion P b Y ε) : Motion P b ⁅X,Y⁆ (ε+ε) := by
  rw [commutatorElement_def]
  refine act.sum (H.mul_mem (H.mul_mem x y) (H.inv_mem x)) (H.inv_mem y)
    (act.invariant x y z) ?_
  intro i v
  rw [act.inv i y]
  simpa only [inv_one] using (ud.inv (P i Y) 1).trans_le (z i v)

end Sketch
end BGT.Gap.Power.Rotations
