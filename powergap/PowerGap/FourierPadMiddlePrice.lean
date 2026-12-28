/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadMiddleRoom

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
open Module Finset
open Growth.ScalarGrid.Compression
open Growth.ScalarGrid.Perturb (Inputs)
open scoped ComplexConjugate Classical RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 960000

set_option exponentiation.threshold 20000000
variable {t d k h n r : ℕ}
open Growth.ScalarGrid.Multiscale Growth.ScalarGrid.Farey

theorem MiddleSizes.slots (b : MiddleSizes d t k h) :
    k*t^355000 ≤ d*t^178000 := by
  have a := Nat.mul_le_mul_right (t^178000) b.card.small
  rw [mul_assoc,←pow_add] at a
  exact a

theorem MiddleSizes.degree (b : MiddleSizes d t k h) (big : 6000001 ≤ t) :
    orderDegree (d*t^100) t (t^177500) (t^12) + 264980*(k*t^355000) ≤ d*t^178002 := by
  have q := degree_price big (le_refl (t^177500)) d 100
  have a := q.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega : 0<t)
    (by decide : 100+177500+19 ≤ 178001)))
  have c : 264980*(k*t^355000) ≤ d*t^178001 := by
    refine (Nat.mul_le_mul (by omega : 264980 ≤ t) b.slots).trans_eq ?_
    rw [mul_left_comm,←pow_succ']
  refine (add_le_add a c).trans ?_
  rw [←two_mul,mul_left_comm,pow_succ' t 178001]
  exact Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ (by omega))

theorem MiddleSizes.ceiling (b : MiddleSizes d t k h) (big : 6000001 ≤ t) :
    ceilingCost k (t^355000) ≤ tower t 178001 ^ d := by
  have e : Real.exp 1 ≤ (2:ℝ)^2 := by
    have v := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    have w := pow_le_pow_left₀ (Real.exp_pos _).le v 2
    rw [←Real.exp_nat_mul] at w
    norm_num at w
    norm_num
    exact w
  have x : 2*(273282*(k*t^355000)) ≤ t^178001*d := by
    rw [←mul_assoc]
    refine (Nat.mul_le_mul (by omega : 2*273282 ≤ t) b.slots).trans_eq ?_
    rw [mul_left_comm,←pow_succ',mul_comm d]
  unfold ceilingCost tower
  rw [show 273282*(↑(k*t^355000):ℝ) = (↑(273282*(k*t^355000):ℕ):ℝ) by norm_cast,←Real.exp_one_pow]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le e _).trans ?_
  rw [←pow_mul,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) x

theorem middle_short (big : 6000001 ≤ t) (b : MiddleSizes d t k h) :
    (tower t 900000)⁻¹^(d*t^100) * ceilingCost k (t^355000) ≤ invPower t 11^(d*t^230000) := by
  have v : 0 < invPower t 11 := inv_pos.mpr (power_pos big _)
  have q := tower_pos t 900000
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm _ (invPower t 11 ^ _),
      ← inv_mul_le_iff₀ (by positivity),←inv_pow]
  have h : (invPower t 11)⁻¹ ^ (d*t^230000) ≤ tower t 230003 ^ d := by
    rw [mul_comm d,pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity)
      (radius_base big) _).trans_eq (tower_raise t 3 230000)) _
  have z := (b.ceiling big).trans (pow_le_pow_left₀ (tower_pos _ _).le
    (tower_mono big (by decide : 178001 ≤ 230003)) d)
  refine (mul_le_mul h z (by unfold ceilingCost; positivity) (pow_nonneg (tower_pos _ _).le _)).trans ?_
  rw [←mul_pow,mul_comm d,pow_mul,tower_raise]
  exact pow_le_pow_left₀ (mul_nonneg (tower_pos _ _).le (tower_pos _ _).le)
    ((tower_join big 230003).trans (tower_mono big (by decide))) _

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
