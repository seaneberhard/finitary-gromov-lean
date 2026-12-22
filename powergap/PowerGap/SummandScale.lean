/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandParameters

/-! The light trace error survives compression at the selected exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


theorem Parameters.trace (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    (d:ℝ)*(power t K₁*(2*(tower t 796200)⁻¹)+power t K₁*(2*(tower t 796200)⁻¹)) +
      (160:ℝ)*power t a ≤ power t (a+1) := by
  have b := s.big
  have km := s.ranges
  have h : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr s.hi
  have u : 4*(d:ℝ)*power t K₁*(tower t 796200)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul,mul_assoc]
    have x := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (power_pos b K₁).le) (by norm_num : (0:ℝ) ≤ 4)
    rw [power_mul] at x
    exact x.trans ((power_gain b (by omega : 3000001+K₁ < 4148002) (by norm_num)).trans
      (scaled_polynomial_le_tower b (by decide) _ (by decide)))
  linarith only [u,power_one b a,power_gain b (by omega : a < a+1)
    (by norm_num : (161:ℝ) ≤ 6000001)]

theorem Parameters.trim (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    power t K₁ * power t (a+1)^2 ≤ (d:ℝ)^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (power_pos s.big e).le
    (show power t e ≤ d from Nat.cast_le.mpr s.low) 2)
  rw [power_pow,power_pow,power_mul]
  have h := s.span
  exact power_mono s.big (by omega)

theorem Parameters.cost (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    16*power t K₁^2*invPower t 11000000 ≤ 1 := by
  rw [power_pow,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos s.big _),one_mul]
  have := s.ranges
  exact power_gain s.big (by omega) (by norm_num)

theorem Parameters.range (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    (d:ℝ)*invPower t 15000005 ≤ invPower t 11000000 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.hi) (invPower_pos s.big _).le).trans
    (power_inv_bound s.big (by decide))

theorem Parameters.fit (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    (d:ℝ)^2 * ((invPower t 15000005)⁻¹ * (9*(tower t 796200)⁻¹)) ≤
      (tower t 796190)⁻¹ := by
  have b := s.big
  rw [invPower,inv_inv,← mul_assoc,← mul_assoc,mul_comm _ (9:ℝ)]
  have h : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr s.hi
  have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
    (power_pos b 15000005).le
  rw [power_pow,power_mul] at u
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 9))
    (inv_nonneg.mpr (tower_pos _ _).le)).trans
      (pay b (by decide) (by norm_num) (by decide) (by decide))

end Summand

end Sketch
end BGT.Gap.Power.Rotations
