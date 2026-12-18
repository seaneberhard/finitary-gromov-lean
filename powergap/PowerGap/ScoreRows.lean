/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PositiveRows

/-! Select a row and then many columns in that row while retaining positive scores. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open TensorProduct InnerProductSpace
variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Finset I} {x : I → E} {g : I → F} {v : E} {a b r : ℝ} {N D : ℕ}

theorem rich_row (ne : s.Nonempty) (r : ℝ) (f : I → I → ℝ)
    (high : r*(s.card:ℝ)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, f i j) :
    ∃ i ∈ s, r ≤ 𝔼 j ∈ s, f i j := by
  apply exists_le_of_le_expect ne
  have p := Nat.cast_pos (α := ℝ) |>.mpr ne.card_pos
  apply le_of_mul_le_mul_left _ p
  apply le_of_mul_le_mul_left _ p
  rw [card_mul_expect,Finset.mul_sum]
  simp_rw [card_mul_expect]
  exact le_trans (le_of_eq (by ring)) high

theorem many_projections (ne : s.Nonempty) (pos : 0 < N)
    (r0 : 0 ≤ r) (small : ∀ i ∈ s, ∀ j ∈ s, ⟪x i,x j⟫ ≤ 1)
    (mean : r*2*(s.card:ℝ)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪x i,x j⟫)
    (eps : (N:ℝ)⁻¹ ≤ r) :
    ∃ i ∈ s, ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*u.card ∧ ∀ j ∈ u, r ≤ ⟪x i,x j⟫ := by
  obtain ⟨i,hi,h⟩ := rich_row ne _ _ mean
  exact ⟨i,hi,positive_fraction ne pos r0 (small i hi)
    ((by linarith only [eps] : r+(N:ℝ)⁻¹ ≤ r*2).trans h)⟩

end Sketch
end BGT.Gap.Power.Rotations
