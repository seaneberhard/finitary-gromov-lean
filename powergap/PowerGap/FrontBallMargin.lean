/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBallSubtract

/-! Paying for the dimension and square root in the final trace estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem fixed_ball_margin (big : 120000000 ≤ t) (dim : d ≤ t^58260000)
    (dp : 1 ≤ (d:ℝ)) (low : tower t 22830000 ≤ a) :
    let r := (tower t 22720000)⁻¹
    let e := ((a:ℝ)^6)⁻¹
    2*(d:ℝ)*((d:ℝ)*((d:ℝ)*(8*(2*r)+2*e)+2*r)) ≤ ((tower t 22718000)⁻¹)^2 := by
  let r := (tower t 22720000)⁻¹
  have tp : 6000001 ≤ t := by omega
  have rp : 0 ≤ r := (inv_pos.mpr (tower_pos _ _)).le
  have g : (a^6)⁻¹ ≤ r := inv_anti₀ (tower_pos _ _)
    (((tower_mono tp (by decide)).trans low).trans
      (le_self_pow₀ ((tower_one _ _).trans low) (by decide)))
  have n : (d:ℝ)*(8*(2*r)+2*(a^6)⁻¹)+2*r ≤ (d:ℝ)*(20*r) := by
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d),
      le_mul_of_one_le_left rp dp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n (Nat.cast_nonneg d))
    (by positivity : 0 ≤ 2*(d:ℝ))).trans ?_
  rw [show 2*(d:ℝ)*((d:ℝ)*((d:ℝ)*(20*r))) = (40*(d:ℝ)^3)*r by ring]
  have b : 40*(d:ℝ)^3 ≤ tower t 22718000 := by
    have j : (40:ℝ) ≤ tower t 3 := le_trans (by norm_num) (tower_big tp _ (by decide))
    exact (mul_le_mul j (pow_le_pow_left₀ (by positivity) (dim_ceiling big dim) 3)
      (by positivity) (tower_pos _ _).le).trans ((pow_succ' _ 3).symm.le.trans
        (tower_raise tp (by decide) (by omega)))
  unfold r
  rw [inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _)
    (pow_pos (tower_pos _ _) _),one_mul]
  exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans
    ((pow_succ' _ 2).symm.le.trans (tower_raise tp (by decide) (by omega)))

end Front
end BGT.Gap.Power.Rotations
