/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRanges

/-! Elementary cost estimates for the inverse powers used in the displacement argument. -/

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

theorem pay_inv {s : ℕ} (p : 1 ≤ α) (n : β ≤ α^s)
    (le : s+j ≤ k) : β*(α^k)⁻¹ ≤ (α^j)⁻¹ := by
  have b : 0 < α := by linarith
  rw [← div_eq_mul_inv,← one_div (α^j),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right n (by positivity)).trans ((pow_add _ _ _).symm.le.trans
    (pow_le_pow_right₀ p le))

theorem inv_shrink {s : ℕ} (p : 1 ≤ α) (le : s ≤ k) :
    (α^k)⁻¹ ≤ (α^s)⁻¹ := by
  have b : 0 < α := by linarith
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ p le)

theorem inv_small (p : 80000 ≤ α) (le : 1 ≤ k) :
    (α^k)⁻¹ ≤ 1/80000 := by
  have b : 1 ≤ α := by linarith
  have z := inv_shrink b le
  rw [pow_one] at z
  rw [one_div]
  exact z.trans ((inv_le_inv₀ (by linarith) (by norm_num)).mpr p)

theorem inv_five (n : ℕ) : invPower n 5 = ((n:ℝ)^5)⁻¹ := by
  simp only [invPower,power,Nat.cast_pow]

theorem freeze_fit (p : 80000 ≤ α) (l : α ≤ β) :
    2*(α^4*(2*(2*(α^24)⁻¹))+(β^100)⁻¹) ≤ (α^12)⁻¹ := by
  have a : 1 ≤ α := by linarith
  have u : 0 < α := by linarith
  have v : 0 < β := u.trans_le l
  have tiny := ((inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_left₀ u.le l 100)).trans (inv_shrink a (by decide : 24 ≤ (100:ℕ)))
  have c : 8*α^4+2 ≤ α^5 := by
    have d : 1 ≤ α^4 := one_le_pow₀ a
    rw [show α^5=α^4*α by ring]
    exact (show 8*α^4+2 ≤ α^4*10 by linarith only [d]).trans
      (mul_le_mul_of_nonneg_left (by linarith only [p]) (by positivity))
  have h := pay_inv a c (by decide : 5+12 ≤ (24:ℕ))
  linarith only [h,tiny]

end Front
end BGT.Gap.Power.Rotations
