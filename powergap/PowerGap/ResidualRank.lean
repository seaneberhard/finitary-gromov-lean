/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RestrictedVariance

/-! The singular directions discarded in one round have rank at most the initial dimension divided by the accumulated gain. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t k q j : ℕ} {a b d l e x : ℝ}

theorem subspace_margin (big : 6000001 ≤ t) (p : 0 < d) (dim : d ≤ power t 300000)
    (h : invPower t 3 < a) :
    2*(invPower t 5/d) ≤ a/d-2*(tower t 4)⁻¹ := by
  have v : (tower t 4)⁻¹ ≤ invPower t 5/d := by
    refine le_trans ((inv_le_inv₀ (tower_pos _ _) (power_pos big (5+300000))).mpr
      (polynomial_le_tower big (by decide) _ (by decide))) ?_
    rw [← power_mul, mul_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (invPower_pos big _).le p dim
  have m := div_le_div_of_nonneg_right ((invPower_gain big (by decide : 3 < 5)
    (by norm_num : (4:ℝ) ≤ 6000001)).trans h.le) p.le
  rw [mul_div_assoc] at m
  linarith only [v,m]

theorem subspace_floor (big : 6000001 ≤ t) (up : j ≤ 4950)
    (low : power t 293598 ≤ d) (dim : d ≤ power t 300000) :
    ∃ k : ℕ, (k:ℝ) ≤ d*invPower t (j+1650) ∧
      invPower t (302000+j) ≤ (k:ℝ)*(invPower t 5/d)^2 := by
  have p := (power_pos big _).trans_le low
  let y := d*invPower t (j+1650)
  have base : 1 ≤ y := by
    rw [show y = d / power t (j+1650) by rw [div_eq_mul_inv],one_le_div (power_pos big _)]
    exact (power_mono big (by omega)).trans low
  refine ⟨⌊y⌋₊,Nat.floor_le (zero_le_one.trans base),?_⟩
  have r : y ≤ 2*(⌊y⌋₊:ℝ) := by
    have h : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using base)
    linarith only [Nat.lt_floor_add_one y, show (1:ℝ) ≤ ⌊y⌋₊ by exact_mod_cast h]
  have s := mul_le_mul_of_nonneg_right dim (invPower_pos big (302000+j)).le
  have u := (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 2)).trans
    ((mul_assoc _ _ _).ge.trans (power_inv_gain big
      (by omega : 300000+(j+1650+5*2) < 302000+j) (by norm_num)))
  rw [div_pow,← mul_div_assoc]
  have v := mul_le_mul_of_nonneg_left u p.le
  rw [← invPower_mul t (j+1650) (5*2),← mul_assoc d (invPower _ _) _,← invPower_pow] at v
  have w := v.trans (mul_le_mul_of_nonneg_right r (sq_nonneg _))
  rw [le_div_iff₀ (sq_pos_of_pos p)]
  linarith only [w]

theorem subspace_eigen (big : 6000001 ≤ t) (p : 0 < d) (dim : d ≤ power t 300000)
    (q : 0 ≤ l) (h : 2*(invPower t 5/d)*l ≤ b+invPower t 5/d*l) :
    invPower t 300005*l ≤ b := by
  have v : invPower t 300005 ≤ invPower t 5/d := by
    rw [← invPower_mul t 5 300000,div_eq_mul_inv,show invPower t 300000 = (power t 300000)⁻¹ from rfl,← div_eq_mul_inv,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (invPower_pos big _).le p dim
  linarith only [h,mul_le_mul_of_nonneg_right v q]

end Sketch
end BGT.Gap.Power.Rotations
