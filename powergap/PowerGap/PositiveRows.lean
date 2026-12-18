/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ScoreIteration

/-! Extract many labels above a threshold and group complex phases. The index type of the original finite set can be infinite. -/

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

theorem positive_fraction {f : I → ℝ} (ne : s.Nonempty)
    (pos : 0 < N) (rp : 0 ≤ r) (small : ∀ i ∈ s, f i ≤ 1)
    (high : r+(N:ℝ)⁻¹ ≤ 𝔼 i ∈ s, f i) :
    ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ N*u.card ∧ ∀ i ∈ u, r ≤ f i := by
  classical
  let u := s.filter fun i => r ≤ f i
  have z := sum_le_sum (s := s) (f := f)
    (g := fun i => r + if r ≤ f i then (1:ℝ) else 0) (by
      intro i hi
      split_ifs with h
      · exact (small i hi).trans (le_add_of_nonneg_left rp)
      rw [add_zero]; exact (not_le.mp h).le)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,← card_mul_expect] at z
  have t : (s.card:ℝ)*(N:ℝ)⁻¹ ≤ u.card := by
    change (s.card:ℝ) * _ ≤ _ + (u.card:ℝ) at z
    linarith only [z,mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) s.card)]
  rw [← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr pos),mul_comm] at t
  have h : s.card ≤ N*u.card := by exact_mod_cast t
  exact ⟨u,filter_subset _ _,card_pos.mp (Nat.pos_of_mul_pos_left
    (ne.card_pos.trans_le h)),h,fun _ l => (mem_filter.mp l).2⟩

theorem complex_cell (ne : s.Nonempty) (f : I → ℂ) (bd : ∀ i ∈ s, ‖f i‖ ≤ 1) (l : ℕ) :
    ∃ u ⊆ s, u.Nonempty ∧ s.card ≤ 2^((l+3)*2)*u.card ∧
      ∀ i ∈ u, ∀ j ∈ u, ‖f i-f j‖ ≤ ((2:ℝ)^l)⁻¹ := by
  classical
  let Z := fun _ : ↥s => (0:ℝ)
  have cost := unit_family_cost s.attach (fun x => f x.val)
    (fun x _ => bd _ x.property) l
  rw [Complex.finrank_real_complex] at cost
  have n : s.attach.Nonempty := card_pos.mp (by rw [card_attach]; exact ne.card_pos)
  obtain ⟨a,_,good,price,agree⟩ := select_data n (by positivity) cost Z (-1)
  have cheap := (card_le_cost (s := s.attach) (A := Z)
    (ρ := -1) (fun _ _ _ _ _ => by unfold Z; norm_num)).trans
      (price.trans (Nat.mul_le_mul_left _ (cost_le_card _ _ _)))
  refine ⟨a.image Subtype.val,?_,good.image _,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  · rw [card_image_of_injective _ Subtype.val_injective]
    rwa [card_attach] at cheap
  intro i hi j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  exact agree k hk m hm

end Sketch
end BGT.Gap.Power.Rotations
