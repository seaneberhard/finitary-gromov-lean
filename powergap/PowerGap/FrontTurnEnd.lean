/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnRepeat
public import PowerGap.FrontTurnFit

/-! An inexpensive record for each rotation contradicts separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


omit [DecidableEq (Rot E)] in
theorem factor_close (tp : 0 < t)
    (size : 4*(finrank ℝ E:ℝ) ≤ (t:ℝ)^j)
    (drop : ‖vec M‖^2*(t:ℝ)^j ≤ (finrank ℝ E:ℝ))
    (rec : ‖W-W*M‖ ≤ ε) : ‖W‖ ≤ 2*ε := by
  have sm : ‖vec M‖^2 ≤ 1/4 := by
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (t:ℝ)^j)]
    linarith only [drop,size]
  have m : ‖M‖ ≤ 1/2 := (norm_lt_vec M).trans (by nlinarith only [sm])
  have h := (norm_mul_le W M).trans (mul_le_mul_of_nonneg_left m (norm_nonneg _))
  linarith only [rec,h,norm_sub_norm_le W (W*M)]

theorem Turning.no_records (h : Turning t p q D R C δ)
    (big : 120000000 ≤ t) (dim : finrank ℝ E ≤ t^58260000) (m : (t:ℝ) ≤ p)
    (rk : finrank ℝ P*t^2 ≤ finrank ℝ E) (fee : l ≤ finrank ℝ E*t^27187899)
    (take : Records D q P R.attach Subtype.val l (((t:ℝ)^2)⁻¹)) : False := by
  have many := h.many
  have ne : R.attach.Nonempty := Finset.card_pos.mp (by rw [card_attach]; exact (Nat.zero_le _).trans_lt many)
  obtain ⟨r,kp,M,_,drop,rec⟩ := h.repeat (fun x _ => x.property) ne rk take 60000000
  have one : r.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    apply Subtype.ext
    by_contra e
    exact (h.apart x x.property y y.property e).not_ge
      ((factor_close (by omega) (turn_small big dim) drop (rec _ hx _ hy)).trans (turn_close big m))
  have small := kp.2.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (turn_fee_fit big fee)))
  rw [card_attach] at small
  exact many.not_ge (small.trans (mul_le_of_le_one_right (Nat.zero_le _) one))

end Front
end BGT.Gap.Power.Rotations
