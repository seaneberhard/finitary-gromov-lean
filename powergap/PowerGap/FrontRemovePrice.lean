/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLowRemoval

/-! Explicit geometric iteration lengths for a small reduced covariance. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


theorem repeat_price {j : ℕ} (big : 120000000 ≤ t) :
    (tower t 5)^(2*t^j) ≤ tower t (j+6) := by
  have pos : 1 ≤ t := by omega
  unfold tower
  rw [← pow_mul,mul_left_comm,← pow_add]
  have a : 5+j+1 = j+6 := by omega
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    ((pow_succ' t (5+j)).symm.le.trans (by rw [a])))

theorem repeat_decay (t j : ℕ) : (2/3:ℝ)^(2*t^j) ≤ (tower t j)⁻¹ := by
  unfold tower
  rw [pow_mul,← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem repeat_fit (big : 120000000 ≤ t) (p : 0 ≤ ε) :
    (tower t 5)^(2*t^10)*(tower t 20*ε) ≤ pairScale t * ε/4 := by
  have a : 6000001 ≤ t := by omega
  have r := (repeat_price (j:=10) big).trans (tower_mono a (by decide : 10+6 ≤ 20))
  have q := tower_pos t 20
  have w : 4 ≤ tower t 20 :=
    (by norm_num : (4:ℝ) ≤ 80000).trans (tower_big a _ (by decide))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),← mul_assoc,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ p
  refine le_trans ?_ (tower_raise a (by decide : 20 < 100) (by omega : 3 ≤ t))
  rw [pow_succ (tower t 20) 2,sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_right r q.le) w (by norm_num) (by positivity)

theorem repeat_small (big : 120000000 ≤ t) :
    0 ≤ localError t ∧ 3*localError t+(2/3:ℝ)^(2*t^10) ≤ 2*(tower t 10)⁻¹ := by
  have a : 6000001 ≤ t := by omega
  have p := tower_pos t 10
  have m : 18*tower t 10 ≤ rankStep t := by
    refine le_trans ?_ (tower_raise a (by decide : 10 < 100000) (by omega : 2 ≤ t))
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (18:ℝ) ≤ 80000).trans (tower_big a _ (by decide))) p.le
  have q := (by positivity : 0 < 18*tower t 10).trans_le m
  have r := one_div_le_one_div_of_le (by positivity : 0 < 18*tower t 10) m
  rw [one_div,one_div,mul_inv] at r
  unfold localError
  exact ⟨by positivity,by linarith only [repeat_decay t 10,r]⟩


end Front
end BGT.Gap.Power.Rotations
