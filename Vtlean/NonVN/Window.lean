import Vtlean.NonVN.Packing
import Vtlean.NonVN.DerivedGenerators

/-!
# Numerical window for one reduction

Quantities x,V,W represent log R, d log R and log w. The count uses
ceil(2V)+1 for the Milnor argument. This avoids rounding a logarithm
in base two and still has the same absolute cost.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {C V x W : ℝ} {k : ℕ}

def factor (x : ℝ) (k : ℕ) := exp (x/(52*k))
def countStep (V : ℝ) := ⌈2*V⌉₊ + 1

structure Window (C x V W : ℝ) (k : ℕ) : Prop where
  large : 2001 ≤ C
  pos : 0 < x
  cost : x ≤ V
  kpos : 1 ≤ (k : ℝ)
  lower : 4*log (C*(2+V)) ≤ W
  upper : W ≤ x/(4000*k)

theorem countStep_le (hV : 0 ≤ V) : (countStep V : ℝ) ≤ 2*V+2 := by
  unfold countStep
  rw [Nat.cast_succ]
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*V)]

theorem countStep_volume {S : Finset G} (hV : volume S (exp x) ≤ V) :
    (ball S (exp x)).card < 2^countStep V := by
  have hn : 2*V < (countStep V : ℝ) := by
    unfold countStep
    rw [Nat.cast_succ]
    linarith [Nat.le_ceil (2*V)]
  have h : log ((ball S (exp x)).card : ℝ) < log ((2:ℝ)^countStep V) := by
    rw [Real.log_pow]
    unfold volume at hV
    nlinarith [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) (countStep V))]
  exact_mod_cast (Real.log_lt_log_iff (card_pos _ _) (by positivity)).mp h

theorem two_depth (hx : 1 ≤ x) :
    x ≤ (2:ℝ)^⌈log x/log 2⌉₊ ∧ (2:ℝ)^⌈log x/log 2⌉₊ ≤ 2*x := by
  have hx' : 0 < x := by linarith
  have hl : 0 < log 2 := by linarith [half_le_log_two]
  have hh := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hx) hl.le)
  constructor
  · apply (Real.log_le_log_iff hx' (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_mul (by norm_num) hx'.ne']
    have ht := mul_lt_mul_of_pos_right hh hl
    rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at ht
    linarith

theorem depth_cost (hx : 1 ≤ x) : (4:ℝ)^depth x ≤ 1024*x^2 := by
  have h := (two_depth hx).2
  unfold depth
  rw [pow_add,show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul,mul_comm 2, pow_mul]
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

theorem depth_decay (hx : 1 ≤ x) :
    ((1:ℝ)/25)^(2^(depth x - 1) : ℕ) ≤ exp (-2*x) := by
  have h := (two_depth hx).1
  have he : 2*x ≤ (↑(2^(depth x-1) : ℕ) : ℝ) := by
    unfold depth
    rw [show ⌈log x/log 2⌉₊+4-1=⌈log x/log 2⌉₊+3 by omega]
    push_cast
    rw [pow_add]
    linarith
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  have h25 : log ((1:ℝ)/25) ≤ -1 := by
    rw [one_div,log_inv]
    have h4 : 1 ≤ log ((2:ℝ)^2) := by
      rw [log_pow]
      push_cast
      linarith [half_le_log_two]
    linarith [h4.trans (log_le_log (by norm_num) (show (2:ℝ)^2 ≤ 25 by norm_num))]
  nlinarith [mul_le_mul_of_nonneg_left h25 (Nat.cast_nonneg (α:=ℝ) (2^(depth x-1)))]

namespace Window
variable (h : Window C x V W k)
include h

theorem big : 2001 ≤ C*(2+V) := by
  have hv := h.pos.trans_le h.cost
  nlinarith [h.large]

theorem one : 1 ≤ W := by
  have he := log_le_log (by norm_num : (0:ℝ) < 2)
    (le_trans (by norm_num : (2:ℝ) ≤ 2001) h.big)
  linarith [h.lower,half_le_log_two]

theorem upper_mul : W * (4000*k) ≤ x :=
  (le_div_iff₀ (by linarith [h.kpos] : 0 < 4000*(k:ℝ))).mp h.upper

theorem large_x : 4000 ≤ x := by nlinarith [h.kpos,h.one,h.upper_mul]

theorem large_w : (C*(2+V))^4 ≤ exp W := by
  have hh : 0 < C*(2+V) := by linarith [h.big]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  simpa using h.lower

theorem base_le : C*(2+V) ≤ exp W :=
  (le_self_pow₀ (by linarith [h.big] : 1 ≤ C*(2+V)) (by norm_num : (4:ℕ) ≠ 0)).trans h.large_w

theorem count_le : (countStep V : ℝ) ≤ exp W := by
  have hv := h.pos.trans_le h.cost
  exact (countStep_le hv.le).trans (le_trans (by nlinarith [h.large]) h.base_le)

theorem factor_large : (C*(2+V))^100 ≤ factor x k := by
  have hh : 0 < C*(2+V) := by linarith [h.big]
  unfold factor
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  push_cast
  apply (le_div_iff₀ (by linarith [h.kpos] : 0 < 52*(k:ℝ))).mpr
  have hw : W ≥ 0 := by linarith [h.one]
  nlinarith [h.upper_mul, mul_le_mul_of_nonneg_right h.lower (Nat.cast_nonneg (α:=ℝ) k),
    mul_nonneg hw (Nat.cast_nonneg (α:=ℝ) k)]

theorem power_le_factor : exp W ^ 60 ≤ factor x k := by
  unfold factor
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  apply (le_div_iff₀ (by linarith [h.kpos] : 0 < 52*(k:ℝ))).mpr
  nlinarith [h.upper_mul,mul_nonneg (show 0 ≤ W by linarith [h.one]) (Nat.cast_nonneg (α:=ℝ) k)]

theorem factor_le_radius : factor x k ≤ exp x := by
  unfold factor
  rw [exp_le_exp]
  exact div_le_self h.pos.le (by linarith [h.kpos])

theorem factor_le_scale (j : Fin k) : factor x k ≤ scale x j := by
  unfold factor scale
  rw [exp_le_exp]
  apply le_trans _ (mul_le_mul_of_nonneg_right (exponent_ge j) h.pos.le)
  apply (div_le_iff₀ (by linarith [h.kpos] : 0 < 52*(k:ℝ))).mpr
  nlinarith [h.kpos,h.pos]

theorem height_le_radius (j : Fin k) : scale x j * factor x k ^ 4 ≤ exp x := by
  have hj : exponent j ≤ 1/4 := by
    unfold exponent
    linarith [show 0 ≤ (j.val:ℝ)/(8*k) by positivity,show (0:ℝ) ≤ 1/(13*k) by positivity]
  unfold scale factor
  rw [← Real.exp_nat_mul, ←Real.exp_add,Real.exp_le_exp]
  push_cast
  have hh : x/(52*k) ≤ x/52 := div_le_div_of_nonneg_left h.pos.le (by norm_num)
    (by linarith [h.kpos])
  nlinarith [h.pos, mul_le_mul_of_nonneg_right hj h.pos.le]

theorem w_floor : 2001 ≤ exp W := h.big.trans h.base_le

theorem word_length : exp (2*W) ≤ factor x k := by
  rw [two_mul,exp_add,←pow_two]
  exact (pow_le_pow_right₀ (by linarith [h.w_floor] : 1 ≤ exp W)
    (by norm_num : (2:ℕ) ≤ 60)).trans h.power_le_factor

theorem layer_cost :
    4^depth x * (2*exp W+2*(countStep V:ℝ)+(countStep V:ℝ)) ≤ exp (2*W) := by
  have hv := h.pos.trans_le h.cost
  have hH : 1 ≤ C*(2+V) := by linarith [h.big]
  have hC : 2001 ≤ C := h.large
  have hx : 1 ≤ x := by linarith [h.large_x]
  have hxH : 2001*x ≤ C*(2+V) := by nlinarith [h.cost]
  have ha : 5120*x^2 ≤ exp W := by
    calc
      _ ≤ (2001*x)^2 := by nlinarith [sq_nonneg x]
      _ ≤ (C*(2+V))^2 := pow_le_pow_left₀ (by positivity) hxH _
      _ ≤ (C*(2+V))^4 := pow_le_pow_right₀ hH (by norm_num)
      _ ≤ _ := h.large_w
  rw [two_mul W,exp_add]
  calc
    _ ≤ 1024*x^2 * (5*exp W) := mul_le_mul (depth_cost hx) (by linarith [h.count_le])
      (by positivity) (by positivity)
    _ = (5120*x^2)*exp W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (exp_pos _).le

theorem milnor_cost :
    (countStep V:ℝ)*(countStep V + 4*exp (2*W)+1) ≤ exp x := by
  have hw : 1 ≤ exp W := by linarith [h.w_floor]
  have hw' : exp W ≤ exp W^2 := by nlinarith
  rw [two_mul,exp_add,←pow_two]
  calc
    _ ≤ exp W * (6*exp W^2) := mul_le_mul h.count_le
      (by nlinarith [h.count_le]) (by positivity) (exp_pos _).le
    _ = 6 * exp W^3 := by ring
    _ ≤ exp W * exp W^3 := mul_le_mul_of_nonneg_right (by linarith [h.w_floor]) (by positivity)
    _ = exp W^4 := by ring
    _ ≤ exp W^60 := pow_le_pow_right₀ hw (by norm_num)
    _ ≤ _ := h.power_le_factor.trans h.factor_le_radius

theorem w_le_word : exp W ≤ exp (2*W) := exp_le_exp.mpr (by linarith [h.one])

theorem seed_cost : (countStep V:ℝ)*(countStep V + 2*exp W+1) ≤ exp x :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith [h.w_le_word,exp_pos W])
    (Nat.cast_nonneg (countStep V))) h.milnor_cost

theorem decay (j : Fin k) :
    ((1:ℝ)/25)^(2^(depth x - 1) : ℕ) ≤ 1/(scale x j * factor x k^4) := by
  apply (depth_decay (by linarith [h.large_x] : 1 ≤ x)).trans
  have hh := h.height_le_radius j
  rw [one_div]
  apply le_trans _ (one_div_le_one_div_of_le
    (by unfold scale factor; positivity) hh |>.trans_eq (one_div _))
  rw [one_div, ← Real.exp_neg,Real.exp_le_exp]
  linarith [h.pos]

end Window

end Vtlean.NonVN
