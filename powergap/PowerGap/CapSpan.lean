/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Cap

/-! The diameter of the orthogonal group bounds the actual length of
any witness that violates the stated cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset
open scoped Pointwise

variable {I F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [DecidableEq (Rot F)] {s : Finset I} {A : I → Rot F} {N q L Z : ℕ}

theorem cap_length (bad : ¬ Cap s A q (2^N) (q*(↑(2^L:ℕ):ℝ)⁻¹)) :
    q < 2*(2^L) := by
  by_contra! large
  have wide : 2 ≤ (q:ℝ)*(↑(2^L:ℕ):ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact_mod_cast large
  apply bad
  intro x _ far
  refine le_trans (card_le_one.mpr ?_) (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
  intro U hu V hv
  by_contra ne
  have diam : ‖op U-op V‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (norm_op U) (norm_op V)).trans (by norm_num))
  exact (far U hu V hv ne).not_ge (diam.trans wide)

theorem cap_span (bad : ¬ Cap s A q (2^N) (q*(↑(2^L:ℕ):ℝ)⁻¹))
    (fit : L+2 ≤ Z) : 2*q ≤ 2^Z := by
  refine (Nat.mul_le_mul_left _ (cap_length bad).le).trans ?_
  rw [← pow_succ',← pow_succ']
  exact Nat.pow_le_pow_right (by decide) fit

end BGT.Gap.Power.Rotations
