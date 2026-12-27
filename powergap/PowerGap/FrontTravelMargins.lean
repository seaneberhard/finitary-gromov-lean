/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWeightPrice

/-! Two error comparisons for all admissible lengths and ambient dimensions. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem travel_margin (big : 120000000 ≤ t) (le : n ≤ heightN t 22710000)
    (e : a ≤ tower t 8) :
    a*((n:ℝ)*(tower t 22713000)⁻¹) ≤ (tower t 22712000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have l : (n:ℝ) ≤ tower t 22710000 := by rw [← height_cast];exact_mod_cast le
  have b : a*(n:ℝ) ≤ tower t 22712000 := by
    refine (mul_le_mul (e.trans (tower_mono h (by decide : 8 ≤ 22710000))) l
      (by positivity) (tower_pos _ _).le).trans ?_
    rw [← sq]
    exact tower_raise h (by decide) (by omega)
  rw [← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))

theorem tail_margin (big : 120000000 ≤ t) (hi : t^53999000 < d)
    (e : a ≤ tower t 8) :
    exp (-((d:ℝ)/10^8))*a ≤ (tower t 22712000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have x : 10^8 * t^22713000 ≤ d := by
    refine (Nat.mul_le_mul_right _ (by omega : 10^8 ≤ t)).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hi.le
  have y : tower t 22713000 ≤ exp ((d:ℝ)/10^8) := by
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) (t^22713000)).trans ?_
    rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp,le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast x
  rw [Real.exp_neg,mul_comm,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (exp_pos _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (e.trans (tower_mono h (by decide : 8 ≤ 22712000)))
    (tower_pos _ _).le).trans ((sq _).symm.le.trans
      ((tower_raise h (by decide) (by omega)).trans y))

end Front
end BGT.Gap.Power.Rotations
