/- Growth project, 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FourierPadMiddleBase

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

theorem middle_log (big : 6000001 ≤ t) {x : ℝ} (p : 0 < x) (c : x ≤ (t:ℝ)^4000000) :
    1 + Real.log x ≤ (t:ℝ)^3 := by
  have t₀ : 6000001 ≤ (t:ℝ) := by exact_mod_cast big
  have t₁ : (1:ℝ) ≤ t := by linarith
  have y := Real.log_le_log p c
  rw [Real.log_pow] at y
  have w : Real.log (t:ℝ) ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans
    (sub_le_self _ (by norm_num))
  have m : (4000000:ℕ) ≤ (t:ℝ) := by exact_mod_cast (by omega : 4000000 ≤ t)
  have b := mul_le_mul m w (Real.log_nonneg t₁) (by positivity)
  have u := mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ t) (sq_nonneg (t:ℝ))
  nlinarith only [u,one_le_pow₀ t₁ (n:=2),y,b]

theorem MiddleSizes.divisors (b : MiddleSizes d t k h) (base : divisorBase ≤ t)
    (rp : 0 < r) (hi : r ≤ t^355000) : divisorBudget r (t^177500) h ≤ k := by
  have big := divisorBase_start.trans base
  have tp : 0 < t := by omega
  have x : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hi₀ : (h:ℝ)+1 ≤ h*(t:ℝ) := by
    have p := b.pos
    exact_mod_cast le_trans (by omega : h+1 ≤ h*2) (Nat.mul_le_mul_left h (by omega : 2 ≤ t))
  have w : ((↑(t^177500):ℝ))^2 ≤ (t:ℝ)^4000000 := by
    rw [Nat.cast_pow,← pow_mul]
    exact pow_le_pow_right₀ x (by decide)
  have c := middle_log big (by positivity) w
  have f : ((Growth.ScalarGrid.Farey.divisors r).card:ℝ) ≤ (t:ℝ)^200 := by
    exact_mod_cast middle_divisors base rp hi
  have q : (h:ℝ)*t^180000 ≤ k := by exact_mod_cast b.small
  unfold divisorBudget
  refine (mul_le_mul_of_nonneg_left c (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right f (by positivity : (0:ℝ) ≤ ↑(t^177500))) hi₀
      (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ t^3)).trans ?_
  rw [Nat.cast_pow,←pow_add, mul_comm _ ((h:ℝ)*t),mul_assoc,mul_assoc,
    ←pow_add,←pow_succ']
  refine le_trans ?_ q
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x (by decide)) (by positivity)

theorem MiddleSizes.margin (b : MiddleSizes d t k h) (big : 6000001 ≤ t) :
    margin k (t^355000) (t^177500) h := by
  have hp := b.pos
  have kp := b.card.pos
  have tp : 0 < t := by omega
  have x : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have w : (↑(k*t^355000):ℝ) ≤ (t:ℝ)^4000000 := by
    exact_mod_cast (Nat.mul_le_mul_right (t^355000) b.top).trans
      ((pow_add t 3000001 355000).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))
  have l := (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans (middle_log big (by positivity) w)
  have a : (128:ℝ) ≤ t := by exact_mod_cast (by omega : 128 ≤ t)
  have j : (h:ℝ)+1 ≤ h*(t:ℝ) := by
    exact_mod_cast le_trans (by omega : h+1 ≤ h*2) (Nat.mul_le_mul_left h (by omega : 2 ≤ t))
  have q : (h:ℝ)*t^180000 ≤ k := by exact_mod_cast b.small
  unfold Growth.ScalarGrid.Multiscale.margin
  refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ ↑(t^177500))) j
      (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ t^3)).trans ?_
  rw [Nat.cast_pow,←pow_succ', mul_comm _ ((h:ℝ)*t),mul_assoc,mul_assoc,
    ←pow_add,←pow_succ']
  refine le_trans ?_ q
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x (by decide)) (by positivity)

end BGT.Gap.Power.Rotations.Sketch.Spectrum.Plane
end
