/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFeeRecursion

/-! Tail of the weighted recurrence at cutoff t⁴. Adapted from CutGram.tier_tail. -/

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


open CutGram
variable {t d r : ℕ} {β : ℝ}


theorem dim_ceiling (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    (d:ℝ) ≤ tower t 3 :=
  poly_under big dim ((by omega : 58260000 ≤ t).trans (Nat.le_self_pow (by decide) _)) (by decide)

theorem growing_tail [Fintype I] (big : 120000000 ≤ t) (dim : d ≤ t^58260000)
    (p : 0 ≤ β) (cost : (Fintype.card I:ℝ)*β ≤ 1) :
    (d:ℝ)*CutGram.weight (2*β) (CutGram.dust (I := I) (t^4)) ≤ invPower t 1500 := by
  have h : 6000001 ≤ t := by omega
  rw [invPower,weight_dust,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (power_pos h _),one_mul]
  have f := absorb_exp p (t^3) (cost.trans (power_one h 3))
  have e : power t 1500 ≤ tower t 3 :=
    dim_ceiling big (Nat.pow_le_pow_right (by omega) (by decide))
  have w := dim_ceiling big dim
  refine (mul_le_mul (mul_le_mul w f (by positivity) (tower_pos _ _).le)
    e (power_pos h _).le (mul_nonneg (tower_pos _ _).le (pow_nonneg (tower_pos _ _).le 8))).trans ?_
  change tower t 3 * (tower t 3)^8 * tower t 3 ≤ tower t 4
  rw [← pow_succ',← pow_succ]
  exact tower_raise h (by decide) (by omega)

theorem growing_dust (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    2*(tower t 10)⁻¹ ≤ ((2:ℝ)^(t^4))⁻¹ ∧ (d:ℝ)*(2*(tower t 10)⁻¹) ≤ 1 := by
  have h : 6000001 ≤ t := by omega
  have m : 2 ≤ tower t 4 := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big h _ (by decide))
  have a : 2*(tower t 10)⁻¹ ≤ (tower t 4)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right m (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))
  have w := (dim_ceiling big dim).trans (tower_mono h (by decide : 3 ≤ 4))
  exact ⟨a,(mul_le_mul w a
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) (tower_pos _ _).le).trans_eq
      (mul_inv_cancel₀ (tower_pos _ _).ne')⟩

end Front
end BGT.Gap.Power.Rotations
