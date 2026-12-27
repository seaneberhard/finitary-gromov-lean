/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontInverse

/-! Uniform margins at the two compressed scales. -/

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

variable {x y u v b d h r w z f t a P J D K : ℕ} {α β γ : ℝ}

theorem grid_room (p : 80000 ≤ α) (d : β ≤ α)
    (g : 0 < γ) (e : γ^100 ≤ α) :
    (α^4)⁻¹ + 2*β*(α^4)⁻¹ ≤ (γ^100)⁻¹ := by
  have a : 1 ≤ α := by linarith
  have c : 1+2*β ≤ α^2 := by
    rw [sq]
    exact (show 1+2*β ≤ α*3 by linarith).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have h := pay_inv a c (by decide : 2+1 ≤ (4:ℕ))
  rw [pow_one,add_mul,one_mul] at h
  exact h.trans ((inv_le_inv₀ (by linarith) (by positivity)).mpr e)

theorem gap_sep (p : 80000 ≤ α) (n : 0 < β) (d : β ≤ α) :
    (α^8)⁻¹ + (α^8)⁻¹ ≤ (β^5)⁻¹ := by
  have a : 1 ≤ α := by linarith
  have h := pay_inv a (show 2 ≤ α^1 by rw [pow_one]; linarith) (by decide : 1+5 ≤ (8:ℕ))
  rw [two_mul] at h
  exact h.trans ((inv_le_inv₀ (by have : 0 < α := n.trans_le d; positivity)
    (by positivity)).mpr (pow_le_pow_left₀ n.le d 5))

theorem gap_short (p : 80000 ≤ α) :
    α*(α^8)⁻¹ ≤ 1/2000 := by
  have a : 1 ≤ α := by linarith
  exact (pay_inv a (pow_one α).symm.le (by decide : 1+4 ≤ (8:ℕ))).trans
    ((inv_small p (by decide)).trans (by norm_num))

theorem gap_time (p : 80000 ≤ α) (n : 0 < β) (d : β ≤ α) :
    2*(α^12)⁻¹ ≤ β⁻¹ := by
  have a : 1 ≤ α := by linarith
  have h := pay_inv a (show 2 ≤ α^1 by rw [pow_one]; linarith) (by decide : 1+1 ≤ (12:ℕ))
  rw [pow_one] at h
  exact h.trans ((inv_le_inv₀ (by linarith) n).mpr d)

end Front
end BGT.Gap.Power.Rotations
