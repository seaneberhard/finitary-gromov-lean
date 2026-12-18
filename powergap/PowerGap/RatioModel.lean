/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Rotations

/-! Applying the rotation bound when no absolute bound on the initial alphabet is available. The centre count comes solely from separation in operator norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

open Rotations Module BGT.Walks

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [DecidableEq (H →L[ℝ] H)] {A B : Finset (H →L[ℝ] H)}
  {m J n K : ℕ}

structure Data (m J n : ℕ) (A B : Finset (H →L[ℝ] H)) : Prop where
  big : 64 ≤ J
  amount : m ≤ A.card
  dim : 4*finrank ℝ H ≤ n
  one : 1 ∈ A
  sub : A ⊆ B
  upper : ∀ X ∈ B, ‖X‖ ≤ 1
  lower : ∀ X ∈ A, ∀ v : H, (1-((J:ℝ)^1599)⁻¹)*‖v‖ ≤ ‖X v‖
  separate : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → 1/1000 < ‖X - Y‖
  inv : ∀ X ∈ A, ∃ Y ∈ A, ‖X * Y - 1‖ ≤ ((J:ℝ)^1599)⁻¹
  cover : ∀ X ∈ A^J, ∃ Y ∈ B, ‖X - Y‖ ≤ ((J:ℝ)^1599)⁻¹

theorem Data.centers (h : Data m J n A B) : B.card ≤ 2^(n^2) := by
  have u := norm_packing B (fun x => x) h.upper
    (fun x hx y hy ne => (h.separate x hx y hy ne).le)
  rw [end_dim] at u
  refine u.trans (Nat.pow_le_pow_right (by decide) ?_)
  simpa only [mul_pow,show (4:ℕ)^2 = 16 by decide] using Nat.pow_le_pow_left h.dim 2

theorem Data.short (h : Data m J n A B) (packing : RotationPacking J n K) : m < K := by
  classical
  have jp : 0 < J := by have := h.big; omega
  have pos : 0 ≤ ((J:ℝ)^1599)⁻¹ := by positivity
  have a := rotation_precision h.big jp le_rfl
  have upper : ∀ X ∈ A, ‖X‖ ≤ 1 := fun X hX => h.upper _ (h.sub hX)
  obtain ⟨W,num,sep,close⟩ := rotate pos a.1 upper h.lower
    (fun _ hx _ hy => h.separate _ (h.sub hx) _ (h.sub hy))
  apply h.amount.trans_lt
  rw [← num]
  apply packing W B (by have := h.dim; omega) h.centers sep h.separate
  intro U hu
  obtain ⟨X,hx,ex⟩ := trace_word upper (trace_alphabet pos h.one upper h.inv close) hu
  obtain ⟨Y,hy,ey⟩ := h.cover _ hx
  refine ⟨Y,hy,?_⟩
  rw [← sub_add_sub_cancel (op U) X Y]
  exact (norm_add_le _ _).trans ((add_le_add ex ey).trans a.2)

/-- The last scale supplies an injective family of compressions and an
approximation for products. No upper bound on m is part of the input. -/
def Realized (m J n : ℕ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (_ : DecidableEq (V →L[ℝ] V))
    (A B : Finset (V →L[ℝ] V)), Data m J n A B

theorem Realized.short (h : Realized m J n) (p : RotationPacking J n K) : m < K := by
  obtain ⟨_,_,_,_,_,_,_,d⟩ := h
  exact d.short p

end BGT.Gap.Power.Ratio
