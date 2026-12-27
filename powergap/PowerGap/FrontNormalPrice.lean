/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTravelPair

/-! Absorb the dimension factors in the fourth-moment and commutator estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem dim_fee (big : 120000000 ≤ t) (dim : d ≤ t^58260000)
    (h : 3 < j) (p : a ≤ 80000) (l : k+1 ≤ t) : a*(d:ℝ)^k ≤ tower t j := by
  have tp : 6000001 ≤ t := by omega
  have r := p.trans (tower_big tp 3 (by decide))
  exact (mul_le_mul r (pow_le_pow_left₀ (by positivity) (dim_ceiling big dim) k)
    (by positivity) (tower_pos _ _).le).trans ((pow_succ' _ _).symm.le.trans
      (tower_raise tp h l))

theorem normal_fourth_price (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    8*(d:ℝ)^6*(tower t 22713000)⁻¹ ≤ (tower t 22712000)⁻¹ ∧
    (d:ℝ)*(((d:ℝ)^2+1)^4*(6*(tower t 22712000)⁻¹)) ≤ ((tower t 22710000)⁻¹)^4 := by
  refine ⟨inv_fee big (by decide) (dim_fee big dim (by decide) (by norm_num) (by omega)),?_⟩
  have h : 6000001 ≤ t := by omega
  have w : (power t 400000000)^2 ≤ tower t 22710000 := by
    rw [power_pow]
    exact poly_under big le_rfl (le_trans (by decide : 400000000*2 ≤ 120000000^2)
      (Nat.pow_le_pow_left big 2)) (by decide)
  have e : (d:ℝ)*(((d:ℝ)^2+1)^4*6) ≤ tower t 22710000 := by
    refine le_trans ?_ ((root_coeff big dim).2.1.le.trans w)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [show 0 ≤ ((d:ℝ)^2+1)^4 by positivity]
  rw [← mul_assoc _ 6,← mul_assoc]
  exact inv_gap big (by decide) e (by omega)

theorem normal_commute_price (big : 120000000 ≤ t) (dim : d ≤ t^58260000) (dp : 1 ≤ (d:ℝ))
    (low : tower t 22830000 ≤ (m:ℝ)) :
    let r := (tower t 22710000)⁻¹
    (d:ℝ)*((d:ℝ)*(8*(2*r)+2*((m:ℝ)^6)⁻¹)+2*r) ≤ (tower t 22708000)⁻¹ := by
  let r := (tower t 22710000)⁻¹
  have rp : 0 ≤ r := (inv_pos.mpr (tower_pos _ _)).le
  have g := six_tiny big low (by decide : 22710000 ≤ 22830000)
  have n : (d:ℝ)*(8*(2*r)+2*((m:ℝ)^6)⁻¹)+2*r ≤ (d:ℝ)*(20*r) := by
    change ((m:ℝ)^6)⁻¹ ≤ r at g
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d),
      le_mul_of_one_le_left rp dp]
  refine (mul_le_mul_of_nonneg_left n (Nat.cast_nonneg d)).trans ?_
  rw [show (d:ℝ)*((d:ℝ)*(20*r)) = (20*(d:ℝ)^2)*r by ring]
  exact inv_fee big (by decide) (dim_fee big dim (by decide) (by norm_num) (by omega))

end Front
end BGT.Gap.Power.Rotations
