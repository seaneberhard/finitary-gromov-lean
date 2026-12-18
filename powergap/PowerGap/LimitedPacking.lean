/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BlockTarget

/-! Rotation packing with an explicit allowance for the logarithm of the number of centers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

def LimitedPacking (p n H c : ℕ) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq (E ≃ₗᵢ[ℝ] E)]
    (W : Finset (E ≃ₗᵢ[ℝ] E)) (B : Finset (E →L[ℝ] E)),
    finrank ℝ E ≤ n → B.card ≤ 2^c →
    (∀ U ∈ W, ∀ V ∈ W, U ≠ V → 1/2000 < ‖op U - op V‖) →
    (∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → 1/1000 < ‖X-Y‖) →
    (∀ U ∈ (symmetric W)^p, ∃ X ∈ B, ‖op U - X‖ ≤ ((p:ℝ)^100)⁻¹) →
    W.card < H

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq (E ≃ₗᵢ[ℝ] E)]
  {W D : Finset (E ≃ₗᵢ[ℝ] E)} {B : Finset (E →L[ℝ] E)}
  {n H c m p q a b : ℕ}

theorem sym_sub (sub : D ⊆ (symmetric W)^a) :
    symmetric D ⊆ (symmetric W)^a := by
  have one : 1 ∈ symmetric W := mem_insert_self _ _
  have inv : ∀ x ∈ symmetric W, x⁻¹ ∈ symmetric W := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rw [inv_one]
      exact one
    apply mem_insert_of_mem
    rcases mem_union.mp hx with h|h
    · exact mem_union_right _ (Finset.mem_inv.mpr ⟨_,h,rfl⟩)
    obtain ⟨y,hy,rfl⟩ := Finset.mem_inv.mp h
    rw [inv_inv]
    exact mem_union_left _ hy
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact one_mem_pow one
  rcases mem_union.mp h with h|h
  · exact sub h
  obtain ⟨y,hy,rfl⟩ := Finset.mem_inv.mp h
  exact BGT.Walks.inv_power inv (sub hy)

theorem sym_words (sub : D ⊆ (symmetric W)^a) (qs : a*q ≤ p) :
    (symmetric D)^q ⊆ (symmetric W)^p := by
  have v := pow_subset_pow_left (n := q) (sym_sub sub)
  rw [← pow_mul] at v
  exact v.trans (pow_subset_pow_right (mem_insert_self _ _) qs)

theorem precision_shrink (pos : 0 < q) (le : q ≤ p) :
    ((p:ℝ)^100)⁻¹ ≤ ((q:ℝ)^100)⁻¹ :=
  (inv_le_inv₀ (pow_pos (by exact_mod_cast (pos.trans_le le) : (0:ℝ) < p) _) (by positivity)).mpr
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) _)

omit [DecidableEq (E ≃ₗᵢ[ℝ] E)] in
theorem centers_apart {X Y : E →L[ℝ] E} {U V : E ≃ₗᵢ[ℝ] E} {ε : ℝ}
    (fine : ε ≤ 1/4000) (sep : 1/1000 < ‖X-Y‖)
    (h : ‖op U-X‖ ≤ ε) (f : ‖op V-Y‖ ≤ ε) : 1/2000 < ‖op U-op V‖ := by
  have x := norm_add_le (X-op U) (op U-Y)
  have y := norm_add_le (op U-op V) (op V-Y)
  rw [sub_add_sub_cancel,norm_sub_rev X (op U)] at x
  rw [sub_add_sub_cancel] at y
  linarith only [x,y,h,f,sep,fine]

end BGT.Gap.Power.Rotations
