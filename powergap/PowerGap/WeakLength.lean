/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeakScale

/-! An explicit weak word budget absorbs both ambient entropy and the additive error required by the tilt. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t k m j q : ℕ} {big : 6000001 ≤ t}

def weakFee (t m : ℕ) := t^19515*m^2+t^2400000+1

theorem weak_fee (big : 6000001 ≤ t) (dim : m ≤ t^300000) :
    2*(weakFee t m:ℝ)*tower t 90 ≤ tower t 100 := by
  have tp : 1 ≤ t := by omega
  have one : 1 ≤ t^2400000 := one_le_pow₀ tp
  have e : t^19515*m^2 ≤ t^2400000 := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 2)).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  let A := tower t 90
  have p : 1 ≤ A := tower_one _ _
  have h : 6 ≤ A := le_trans (by norm_num) (tower_big big _ (by decide))
  have f : (weakFee t m:ℝ) ≤ 3*A^3 := by
    refine (Nat.cast_le.mpr (show weakFee t m ≤ 3*(t^800000)^3 by
      rw [← pow_mul]
      change weakFee t m ≤ 3*t^2400000
      unfold weakFee
      omega)).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow (t^800000)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (polynomial_le_tower big (by decide) _ (by decide)) 3) (by norm_num)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 2))
    (tower_pos _ _).le).trans ?_
  calc
    _ = 6*A^4 := by change 2*(3*A^3)*A = _; ring
    _ ≤ A*A^4 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := (pow_succ' _ _).symm.le.trans (tower_raise big (by decide) (by omega))

theorem weak_error (big : 6000001 ≤ t) (k : ℕ) (dim : m ≤ t^300000)
    (step : (j:ℝ)*slack big k 100 ≤ 2) :
    (↑(j*weakFee t m:ℕ):ℝ)*(weak big).δ k ≤ (tower t 90)⁻¹ := by
  rw [← one_div,le_div_iff₀ (tower_pos _ _)]
  apply le_of_mul_le_mul_right _ (tower_pos t 100)
  calc
    _ = (j*slack big k 100)*((weakFee t m:ℝ)*tower t 90) := by
      rw [Nat.cast_mul,slack]; ring
    _ ≤ 2*((weakFee t m:ℝ)*tower t 90) :=
      mul_le_mul_of_nonneg_right step (mul_nonneg (by positivity) (tower_pos _ _).le)
    _ ≤ _ := by rw [← mul_assoc,one_mul]; exact weak_fee big dim

theorem weak_allowed (big : 6000001 ≤ t) (k : ℕ)
    (e : (q:ℝ)*(weak big).δ k ≤ (tower t 90)⁻¹) : Allowed big k q := by
  have p := weak_delta big k
  have bound : (q:ℝ) ≤ tower t 19515 := by
    apply le_of_mul_le_mul_right _ p
    exact e.trans ((inv_le_one_of_one_le₀ (tower_one _ _)).trans
      ((by linarith : 1 ≤ 2+(weak big).δ k).trans (weak_box big k)))
  have v : 4*power t 300000 ≤ tower t 90 :=
    (power_gain big (by decide : 300000 < 300001) (by norm_num)).trans
      (polynomial_le_tower big (by decide) _ (by decide))
  refine ⟨?_,?_,?_⟩
  · have w := bound.trans (tower_mono big (by decide : 19515 ≤ 19700))
    unfold tower at w
    unfold testLength
    exact_mod_cast w
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [testError,invPower,← div_eq_mul_inv,← one_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2),
      div_mul_eq_mul_div,div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul]
    linarith only [v]
  · rw [testError,invPower,← div_eq_mul_inv,← one_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2),
      div_mul_eq_mul_div,div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul,mul_assoc]
    have u : 2*power t 300000 ≤ tower t 19515 :=
      (power_gain big (by decide : 300000 < 300001) (by norm_num)).trans
        (polynomial_le_tower big (by decide) _ (by decide))
    exact (mul_le_mul bound u (mul_nonneg (by norm_num) (power_pos big _).le)
      (tower_pos _ _).le).trans ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

end Sketch
end BGT.Gap.Power.Rotations
