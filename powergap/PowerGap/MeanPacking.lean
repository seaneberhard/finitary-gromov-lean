/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeanVariance

/-! Distinguish translates of a concentrated cluster after rounding to a polynomially finer net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

variable {I : Type} {s : Finset I} {A : I → Rot E} {r : ℝ}

theorem product_apart (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ε < separation (A i) (A j))
    (ap : Apart a r) (diam : ∀ X ∈ a, ∀ Y ∈ a, separation X Y ≤ ε/2)
    (fine : 2*δ ≤ r) (gap : 4*δ ≤ ε)
    {i j : I} (x : i ∈ s) (y : j ∈ s) (w : X ∈ a) (v : Y ∈ a)
    (h : separation (A i*X) (A j*Y) ≤ δ+δ) : i = j ∧ X = Y := by
  have k : i = j := by
    by_contra ne
    have q := separation_tri (A i*X) (A j*Y) (A j*X)
    rw [separation_right,separation_left] at q
    linarith only [h,q,gap,diam Y v X w,sep i x j y ne]
  subst j
  rw [separation_left] at h
  exact ⟨rfl,by_contra fun ne => (ap X w Y v ne).not_ge (by linarith only [fine,h])⟩

theorem translate_count (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ε < separation (A i) (A j))
    (ap : Apart a r) (diam : ∀ X ∈ a, ∀ Y ∈ a, separation X Y ≤ ε/2)
    (fine : 2*δ ≤ r) (gap : 4*δ ≤ ε)
    (cl : ∀ i ∈ s, ∀ X ∈ a, ∃ Z ∈ c, separation (A i*X) Z ≤ δ) :
    s.card*a.card ≤ c.card := by
  have ex : ∀ z ∈ s ×ˢ a, ∃ Z ∈ c, separation (A z.1*z.2) Z ≤ δ :=
    fun z w => cl z.1 (mem_product.mp w).1 z.2 (mem_product.mp w).2
  choose! g f u using ex
  rw [← card_product]
  refine card_le_card_of_injOn g f ?_
  intro x hx y hy h
  have q := u x hx
  rw [h] at q
  have m := u y hy
  rw [separation_symm] at m
  have z := product_apart sep ap diam fine gap (mem_product.mp hx).1 (mem_product.mp hy).1
    (mem_product.mp hx).2 (mem_product.mp hy).2
    ((separation_tri _ _ _).trans (add_le_add q m))
  exact Prod.ext z.1 z.2

end Sketch
end BGT.Gap.Power.Rotations
