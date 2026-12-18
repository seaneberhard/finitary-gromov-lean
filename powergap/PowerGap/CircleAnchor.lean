/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CircleDeficit

/-! Average over anchors. The same exceptional set works for every pair of retained indices. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {B : Type} [Fintype B] {H : ℕ} {ε : ℝ}

theorem common_arc [Nonempty B] (z : B → ℂ) (u : ∀ i, ‖z i‖ = 1) (pos : 0 < H)
    (h : ∀ j < H, Fintype.card B - ‖∑ i, (z i)^j‖ ≤ Fintype.card B * ε^2) :
    ∃ s : Finset B, (s.card : ℝ) ≤ 4 * Fintype.card B * ε^2 ∧
      ∀ i ∉ s, ∀ j ∉ s, ‖z i - z j‖ ≤ 8/H := by
  have v : ∑ i, ∑ l, deficit H (z i) (z l) ≤
      ∑ _ : B, (H:ℝ)*(2*Fintype.card B*ε^2) := by
    refine (total_deficit z u h).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty v
  let s := univ.filter fun j => 4/H < ‖z i - z j‖
  have ok (j : B) (n : j ∉ s) : ‖z i - z j‖ ≤ 4/H :=
    le_of_not_gt fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩)
  refine ⟨s,?_,?_⟩
  · have t : ∑ _l ∈ s, (H : ℝ)/2 ≤ ∑ l, deficit H (z i) (z l) := by
      refine (sum_le_sum (fun l hl => deficit_far (u i) (u l) pos
        (mem_filter.mp hl).2)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ s)
        (fun l _ _ => deficit_nonneg (u i) (u l) H)
    rw [sum_const,nsmul_eq_mul] at t
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < H by positivity)
    linarith only [t,hi]
  intro j hj l hl
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z i) _).trans ?_
  rw [norm_sub_rev (z j)]
  exact (add_le_add (ok j hj) (ok l hl)).trans_eq (by ring)

theorem adequate_arc [Nonempty B] (z : B → ℂ) (u : ∀ i, ‖z i‖ = 1) (pos : 0 < H)
    (h : ∀ j < H, Fintype.card B - ‖∑ i, (z i)^j‖ ≤ Fintype.card B * ε^2)
    {k : ℕ} (low : 64*k*ε^2 ≤ 1) :
    ∃ s : Finset B, 16*k*s.card ≤ Fintype.card B ∧
      ∀ i ∉ s, ∀ j ∉ s, ‖z i - z j‖ ≤ 8/H := by
  obtain ⟨s,hc,hp⟩ := common_arc z u pos h
  refine ⟨s,?_,hp⟩
  suffices 16 * (k:ℝ) * s.card ≤ Fintype.card B by exact_mod_cast this
  have e := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 16*(k:ℝ))
  have g := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) (Fintype.card B))
  linarith only [e,g]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
