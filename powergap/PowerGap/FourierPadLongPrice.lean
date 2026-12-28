/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadLongRoom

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

theorem LongSizes.slots (b : LongSizes d t k h) :
    k*t^580000 ≤ d*t^229000 := by
  have a := Nat.mul_le_mul_right (t^229000) b.card.small
  rw [mul_assoc,←pow_add] at a
  exact a

theorem LongSizes.degree (b : LongSizes d t k h) (big : 6000001 ≤ t) :
    264980*(k*t^580000) ≤ d*t^229001 := by
  refine (Nat.mul_le_mul (by omega : 264980 ≤ t) b.slots).trans_eq ?_
  rw [mul_left_comm,←pow_succ']

theorem LongSizes.ceiling (b : LongSizes d t k h) (big : 6000001 ≤ t) :
    ceilingCost k (t^580000) ≤ tower t 229001 ^ d := by
  have e : Real.exp 1 ≤ (2:ℝ)^2 := by
    have v := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
    have w := pow_le_pow_left₀ (Real.exp_pos _).le v 2
    rw [←Real.exp_nat_mul] at w
    norm_num at w
    norm_num
    exact w
  have x : 2*(273282*(k*t^580000)) ≤ t^229001*d := by
    rw [←mul_assoc]
    refine (Nat.mul_le_mul (by omega : 2*273282 ≤ t) b.slots).trans_eq ?_
    rw [mul_left_comm,←pow_succ',mul_comm d]
  unfold ceilingCost tower
  rw [show 273282*(↑(k*t^580000):ℝ) = (↑(273282*(k*t^580000):ℕ):ℝ) by norm_cast,←Real.exp_one_pow]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le e _).trans ?_
  rw [←pow_mul,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) x

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
