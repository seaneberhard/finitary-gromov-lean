/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPairFourth

/-! Room for the fourth power estimates at the transverse scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem pair_margin (big : 120000000 ≤ t) (dim : d ≤ t^58260000) (y : RootWindow t u) :
    8*(d:ℝ)^6*(tower u 758469)⁻¹ ≤ ((tower t 22722000)⁻¹)^2 ∧
    (power t 400000000)^2*((tower t 22722000)⁻¹)^2 ≤ ((tower t 22720000)⁻¹)^4 := by
  have h : 6000001 ≤ t := by omega
  have b : power t 400000000 ≤ tower t 22720000 :=
    poly_under big le_rfl (le_trans (by decide : 400000000 ≤ 120000000^2)
      (Nat.pow_le_pow_left big 2)) (by decide)
  refine ⟨(pulse_noise big y dim).2.1.trans ?_,?_⟩
  · rw [inv_pow,inv_pow]
    apply inv_anti₀ (pow_pos (tower_pos _ _) _)
    exact (pow_le_pow_left₀ (tower_pos _ _).le (tower_mono h (by decide)) 2).trans
      (pow_le_pow_right₀ (tower_one _ _) (by decide))
  rw [← mul_pow,show (4:ℕ) = 2*2 by decide,pow_mul]
  apply pow_le_pow_left₀ (mul_nonneg (power_pos h _).le (inv_pos.mpr (tower_pos _ _)).le)
  rw [inv_pow,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _),one_mul]
  exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans
    ((pow_succ' _ 2).symm.le.trans (tower_raise h (by decide) (by omega)))

end Front
end BGT.Gap.Power.Rotations
