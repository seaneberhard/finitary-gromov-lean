/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SummandCore
public import PowerGap.SummandPayment

/-! Use the second cutoff at an inverse polynomial scale. All errors fit in the original arc and plane estimates. -/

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


theorem Parameters.cut (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    (d:ℝ)*invPower t 3000005 ≤ 1/4 ∧
    cutError d (invPower t 3000005) (tower t 912240)⁻¹ ≤ (tower t 912200)⁻¹ ∧
    (tower t 912240)⁻¹*(invPower t 3000005)⁻¹*(invPower t 3000005)⁻¹ ≤
      (tower t 912200)⁻¹ := by
  have b := s.big
  have h : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr s.hi
  refine ⟨?_,?_,?_⟩
  · have x := (mul_le_mul_of_nonneg_right h (invPower_pos b _).le).trans
      (power_inv_bound b (by decide : 3000001+1 ≤ 3000005))
    exact x.trans ((invPower_tiny b (by decide)).trans (by norm_num))
  · rw [cutError,invPower,inv_inv,← mul_assoc,← mul_assoc,mul_comm _ (2:ℝ)]
    have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
      (power_pos b 3000005).le
    rw [power_pow,power_mul] at u
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
      (inv_nonneg.mpr (tower_pos _ _).le)).trans
        (pay b (by decide) (by norm_num) (by decide) (by decide))
  rw [invPower,inv_inv,mul_assoc,power_mul,mul_comm]
  exact tower_fraction b (by decide : 3 < 912240) (by decide)
    (scaled_polynomial_le_tower b (by decide) _ (by decide))

theorem Parameters.fraction (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    4*t^a < d ∧ 2560*power t a ≤ d := by
  have h := s.span
  have u := (step s.big (by omega : a < e) (by decide : 2560 ≤ 6000001)).trans s.low
  have z := s.big
  exact ⟨(Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by omega : 0 < t) _)).trans_le u,
    by unfold power; exact_mod_cast u⟩

theorem Parameters.large (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) (le : x ≤ 1/2) (nn : 0 ≤ x) :
    1280*power t a + 2*(d:ℝ)*x^2 ≤ d := by
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn le 2) (Nat.cast_nonneg (α := ℝ) d)
  linarith only [z,s.fraction.2]

theorem Parameters.basic (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    8*(((t^a+t^a:ℕ)):ℝ)+2*(d:ℝ)*(3*(tower t 912270)⁻¹)^2 ≤ (d:ℝ)*1^2 ∧
    8*((160*t^a:ℕ):ℝ)+2*(d:ℝ)*((tower t 912160)⁻¹+(tower t 912160)⁻¹+
      (invPower (t^3000001) 5+invPower (t^3000001) 5))^2 ≤ (d:ℝ) := by
  have b := s.big
  have u := (tower_pos t 912270).le
  have v := (tower_pos t 912160).le
  have z := invPower_pos b 15000005
  constructor
  · rw [Nat.cast_add,one_pow,mul_one]
    have y := s.large (by linarith only [unit b (by decide : 2 ≤ 912270)] :
      3*(tower t 912270)⁻¹ ≤ 1/2) (by positivity)
    unfold power at y
    linarith only [y,Nat.cast_nonneg (α := ℝ) (t^a)]
  rw [gap_eq,Nat.cast_mul,Nat.cast_ofNat]
  have h := invPower_tiny b (by decide : 1 ≤ 15000005)
  rw [← mul_assoc,show (8:ℝ)*160 = 1280 by norm_num]
  exact s.large (by linarith only [h,unit b (by decide : 2 ≤ 912160)]) (by positivity)

end Summand

end Sketch
end BGT.Gap.Power.Rotations
