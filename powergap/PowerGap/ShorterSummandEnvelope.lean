/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PilotPrelude
public import PowerGap.ShorterCircleKernel
public import PowerGap.ShorterJetRoom
public import PowerGap.ShorterSignAverage
public import PowerGap.ShorterSpectralMinor
public import PowerGap.ShorterSummandBudget

/-! Separate the dimension bounds from the calculations with tower scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


structure Parameters (t e i d a K₁ h₁ J₁ p₁ z₁ : ℕ) : Prop where
  big : 6000001 ≤ t
  lo : 2309996 ≤ e
  low : t^e ≤ d
  high : d ≤ t^(e+1)
  hi : d ≤ t^3000001
  start : 20 ≤ i
  stop : i ≤ 311557
  span : 2*a+K₁+2 ≤ 2*e
  ranges : i ≤ h₁ ∧ h₁ ≤ K₁ ∧ K₁ ≤ 695000
  mass : 384*d*p₁ < t^(e-h₁)*t^K₁
  reserve : 3000013 ≤ e+J₁-i
  fee : e+J₁-i < e+z₁

theorem step (big : 6000001 ≤ t) (le : k < j) (num : i ≤ 6000001) :
    i*t^k ≤ t^j := by
  refine (Nat.mul_le_mul_right _ (num.trans big)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) le

theorem scaled_polynomial_le_tower (big : 6000001 ≤ t) (l : k ≤ 25000000) (j : ℕ) (large : 3 ≤ j) :
    (↑(t^k:ℕ):ℝ) ≤ tower t j := by
  have tp : 1 ≤ t := by omega
  have room : k ≤ t^2 := by
    exact l.trans ((by decide : 25000000 ≤ (6000001:ℕ)^2).trans (Nat.pow_le_pow_left big 2))
  have b : t^k ≤ (2:ℕ)^(t^j) := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ room).trans
      ((pow_succ' t 2).symm.le.trans (Nat.pow_le_pow_right tp large)))
  unfold tower
  exact_mod_cast b

theorem cap (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) ≤ tower t 3 :=
  (Nat.cast_le.mpr dim).trans (scaled_polynomial_le_tower big (by decide) _ (by decide))

theorem pay (big : 6000001 ≤ t) (le : k ≤ 25000000) (num : x ≤ 80000)
    (large : 4 < j) (room : i < j) :
    x*power t k*(tower t j)⁻¹ ≤ (tower t i)⁻¹ :=
  tower_fraction big large room (tower_times big (tower_up big 3 (by decide) num)
    (scaled_polynomial_le_tower big le 3 (by decide)) (by decide) (by decide) (Nat.cast_nonneg _))

theorem unit (big : 6000001 ≤ t) (h : 2 ≤ k) : (tower t k)⁻¹ ≤ 1/80000 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (tower_big big k h)

theorem tower_nat (t k : ℕ) : ((2^(t^k):ℕ):ℝ) = tower t k := by
  rw [tower,Nat.cast_pow,Nat.cast_ofNat]

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Two applications of the almost-invariant-vector argument at the longer scales. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}

theorem core_room (big : 6000001 ≤ t) :
    8/((2^(t^695300):ℕ):ℝ) ≤ ((tower t 695270)⁻¹)^2 := by
  rw [tower_nat,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) 2),
    one_mul]
  exact (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
    (tower_raise big (by decide : 695270 < 695271) (by omega)) (sq_nonneg _) (tower_pos _ _).le).trans
    (radix_product big (by decide) (by decide))

theorem core_walk (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) * (5*((2^(t^695260):ℕ):ℝ)*(tower t 695270)⁻¹)^2 ≤ 1 := by
  rw [tower_nat,← div_eq_mul_inv,div_pow,← mul_div_assoc,
    div_le_iff₀ (pow_pos (tower_pos _ _) _),one_mul]
  have a : 5*tower t 695260 ≤ tower t 695261 :=
    (mul_le_mul_of_nonneg_right ((by norm_num : (5:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (tower_pos t 695260).le).trans (radix_product big (by decide) (by decide))
  refine le_trans ?_ (le_self_pow₀ (tower_one t 695270) (by decide : 2 ≠ 0))
  exact (mul_le_mul (cap big dim)
    ((pow_le_pow_left₀ (by have := tower_pos t 695260; positivity) a 2).trans
      (tower_raise big (by decide : 695261 < 695262) (by omega))) (sq_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide))

theorem core_many (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    4*(d:ℝ) < ((2^(t^695260):ℕ):ℝ)*((tower t 695240)⁻¹)^2 := by
  rw [tower_nat,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
  have a : 4*(d:ℝ) < tower t 4 := by
    have h := (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (cap big dim) (Nat.cast_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide : 3 < 4) (by decide))
    linarith only [h,tower_pos t 4]
  exact (mul_lt_mul_of_pos_right a (pow_pos (tower_pos _ _) _)).trans_le
    ((mul_le_mul_of_nonneg_left (tower_raise big (by decide : 695240 < 695241) (by omega))
      (tower_pos t 4).le).trans (radix_product big (by decide) (by decide)))


end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The light trace error survives compression at the selected exponent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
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
    (d:ℝ)*(power t K₁*(2*(tower t 695200)⁻¹)+power t K₁*(2*(tower t 695200)⁻¹)) +
      (160:ℝ)*power t a ≤ power t (a+1) := by
  have b := s.big
  have km := s.ranges
  have h : (d:ℝ) ≤ power t 3000001 := Nat.cast_le.mpr s.hi
  have u : 4*(d:ℝ)*power t K₁*(tower t 695200)⁻¹ ≤ 1 := by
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
    (d:ℝ)^2 * ((invPower t 15000005)⁻¹ * (9*(tower t 695200)⁻¹)) ≤
      (tower t 695190)⁻¹ := by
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
end BGT.Gap.Power.Rotations.Shorter
end

/-! Selected dimension covers the required fraction and the translated phase cost fits. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


theorem Parameters.population (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    4*(160*t^a) + 8*t^(h₁+4-i)*t^(e-h₁) ≤ 3*d := by
  have z := s.start
  have p := s.lo
  have caps := s.ranges
  have rich := s.reserve
  have fee := s.fee
  have h := s.span
  rw [← mul_assoc,mul_assoc 8,← pow_add]
  have u := (step s.big (by omega : a < e) (by decide : 4*160 ≤ 6000001)).trans s.low
  have v := (step s.big (by omega : (h₁+4-i)+(e-h₁) < e)
    (by decide : 8 ≤ 6000001)).trans s.low
  omega

theorem Parameters.test (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    4*((d:ℝ)*invPower t (i-3+3)) ≤ power t (h₁+4-i)*power t (e-h₁) := by
  rw [← mul_assoc,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos s.big _),power_mul,power_mul]
  have z := s.start
  have h := s.stop
  have p := s.lo
  have caps := s.ranges
  have rich := s.reserve
  have fee := s.fee
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.high) (by norm_num : (0:ℝ) ≤ 4)).trans
    (power_gain s.big (by omega) (by norm_num))

theorem Parameters.labels (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    (t^695270+3)*2 ≤ t^(e+J₁-i) ∧ 20*d+(t^695270+3)*2 ≤ t^3000004 := by
  have z := s.big
  have y := s.stop
  have h := step z (by decide : 695270 < 3000001) (by decide : 8 ≤ 6000001)
  have u : 0 < t^695270 := pow_pos (by omega : 0 < t) _
  have v := s.hi
  have w := step z (by decide : 3000001 < 3000004) (by decide : 21 ≤ 6000001)
  have p := s.lo
  have caps := s.ranges
  have rich := s.reserve
  have fee := s.fee
  have k := Nat.pow_le_pow_right (by omega : 0 < t) (by omega : 3000001 ≤ e+J₁-i)
  omega

theorem Parameters.charge (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    t^(e+J₁-i)+(t^695270+3)*2 ≤ d*t^(z₁) := by
  have p := s.lo
  have caps := s.ranges
  have rich := s.reserve
  have fee := s.fee
  have z := s.stop
  have w := s.labels.1
  refine (show _ ≤ 2*t^(e+J₁-i) by omega).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ s.low)
  rw [← pow_add]
  exact step s.big (by omega) (by decide)

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Pay for simultaneous correction before taking words. The subsequent errors are still within the fine packing radius. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


theorem pinch_price (big : 6000001 ≤ t) (lo : k ≤ 3000001) :
    power t k*(2*(tower t 695190)⁻¹) ≤ 1/2 ∧
    2*(tower t 695200)⁻¹+4*power t k*(tower t 695190)⁻¹ ≤ (tower t 695180)⁻¹ := by
  have h := pay big (by omega : k ≤ 25000000) (by norm_num : (8:ℝ) ≤ 80000)
    (by decide : 4 < 695190) (by decide : 695180 < 695190)
  have v := tower_fraction big (by decide : 3 < 695200) (by decide : 695180 < 695200)
    (tower_up big 3 (by decide) (by norm_num : (4:ℝ) ≤ 80000))
  constructor
  · linarith only [h,unit big (by decide : 2 ≤ 695180)]
  linarith only [h,v]

theorem gap_eq (t : ℕ) : invPower (t^3000001) 5 = invPower t 15000005 := by
  unfold invPower power
  rw [← pow_mul]

theorem gap_slack (big : 6000001 ≤ t) :
    wordEps (t^694900) ≤ invPower (t^3000001) 5 := by
  rw [gap_eq,invPower,← one_div]
  change (tower t 694900)⁻¹ ≤ _
  rw [← one_div]
  exact one_div_le_one_div_of_le (power_pos big 15000005) (scaled_polynomial_le_tower big
    (by decide : 15000005 ≤ 25000000) 694900 (by decide))

theorem Parameters.budget (s : Parameters t e i d a K₁ h₁ J₁ p₁ z₁) :
    SummandBudget t e i K₁ h₁ J₁ p₁ d (t^a) (t^695270) (t^(h₁+4-i)) (tower t 695200)⁻¹
      (tower t 695160)⁻¹ (tower t 695180)⁻¹ (tower t 695190)⁻¹
        (power t (a+1)) (invPower t 15000005) (invPower t 11000000) := by
  have b := s.big
  have bounds := s.ranges
  obtain ⟨pinch,price⟩ := pinch_price b (by omega : h₁+4-i ≤ 3000001)
  refine ⟨(unit b (by decide : 2 ≤ 695200)).trans_lt (by norm_num),s.trace,s.trim,s.cost,
    s.mass,invPower_pos b _,s.range,s.population,s.fit,pinch,price,(inv_pos.mpr (tower_pos _ _)).le,
    wordEps_mono (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 695160 ≤ 695180)),?_,
    wordEps_mono (step b (by decide) (by decide)),s.labels.1,
    le_rfl,?_,?_,?_,gap_slack b,s.test,s.labels.2,?_,?_,s.hi⟩
  · rw [tower_nat]
    exact tower_fraction b (by decide) (by decide) le_rfl
  · have := s.span
    exact (step b (by omega : a < e) (by decide)).trans s.low
  · exact (unit b (by decide)).trans (by norm_num)
  · linarith only [unit b (by decide : 2 ≤ 695160)]
  · have := s.stop
    omega
  · have := s.lo
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans s.low

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Use the second cutoff at an inverse polynomial scale. All errors fit in the original arc and plane estimates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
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
    cutError d (invPower t 3000005) (tower t 695240)⁻¹ ≤ (tower t 695200)⁻¹ ∧
    (tower t 695240)⁻¹*(invPower t 3000005)⁻¹*(invPower t 3000005)⁻¹ ≤
      (tower t 695200)⁻¹ := by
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
  exact tower_fraction b (by decide : 3 < 695240) (by decide)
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
    8*(((t^a+t^a:ℕ)):ℝ)+2*(d:ℝ)*(3*(tower t 695270)⁻¹)^2 ≤ (d:ℝ)*1^2 ∧
    8*((160*t^a:ℕ):ℝ)+2*(d:ℝ)*((tower t 695160)⁻¹+(tower t 695160)⁻¹+
      (invPower (t^3000001) 5+invPower (t^3000001) 5))^2 ≤ (d:ℝ) := by
  have b := s.big
  have u := (tower_pos t 695270).le
  have v := (tower_pos t 695160).le
  have z := invPower_pos b 15000005
  constructor
  · rw [Nat.cast_add,one_pow,mul_one]
    have y := s.large (by linarith only [unit b (by decide : 2 ≤ 695270)] :
      3*(tower t 695270)⁻¹ ≤ 1/2) (by positivity)
    unfold power at y
    linarith only [y,Nat.cast_nonneg (α := ℝ) (t^a)]
  rw [gap_eq,Nat.cast_mul,Nat.cast_ofNat]
  have h := invPower_tiny b (by decide : 1 ≤ 15000005)
  rw [← mul_assoc,show (8:ℝ)*160 = 1280 by norm_num]
  exact s.large (by linarith only [h,unit b (by decide : 2 ≤ 695160)]) (by positivity)

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The minor size may be chosen independently in the original space and on the projected vectors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t d e n j i k m l r M L H a z : ℕ}

theorem arcThreshold_few_at (small : ((Rotations.Shorter.splitAt e)+20) ≤ a) (big : 6000001 ≤ t) (_lo : 2309995 ≤ e)
    (dim : d ≤ t^(e+1)) :
    3000*((d:ℝ)*arcThreshold t e ^2) ≤ ((t^a:ℕ):ℝ) := by
  have h : (d:ℝ) ≤ power t (e+1) := by unfold power; exact_mod_cast dim
  change _ ≤ power t a
  rw [arcThreshold,sq,invPower_mul,← mul_assoc,invPower,← div_eq_mul_inv,
    div_le_iff₀ (power_pos big _),power_mul]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
    (power_gain big (by omega) (by norm_num))

theorem resonance_exponent_at (big : 6000001 ≤ t) (size : 1024 ≤ d) (cap : j+5 ≤ 695360+a) :
    t^3*(d*t^j) ≤ t^695360*(d/1024*t^a) := by
  have b : d ≤ d/1024*t :=
    (show d ≤ d/1024*2048 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  rw [mul_left_comm,← pow_add,mul_left_comm (t^695360),← pow_add]
  refine (Nat.mul_le_mul_right _ b).trans ?_
  rw [mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem resonance_decay_at (big : 6000001 ≤ t) (size : 1024 ≤ d) (cap : j+5 ≤ 695360+a)
    (ip : i ≤ 3000001) :
    (tower t 695360)⁻¹^(d/1024*t^a) ≤ invPower t i^(d*t^j) := by
  rw [invPower,inv_pow,inv_pow]
  apply (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (pow_pos (power_pos big _) _)).mpr
  refine (pow_le_pow_left₀ (power_pos big _).le
    (polynomial_le_tower big (by omega) 3 (by decide)) _).trans ?_
  rw [tower,tower,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (resonance_exponent_at big size cap)

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! A gap in scalar traces and the same gap for all the relevant powers allow a degree-two test on pairs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {δ ε : ℝ} {L l k t e j m n i a z : ℕ}
  {I : Type} {S : Finset I} {R : I → Rot E} {D : Finset (Rot E)}

set_option exponentiation.threshold 25000000

abbrev GapAt (t e i : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) :=
  Early D J (arcThreshold t e) (invPower t (i+2))

theorem gap_room (big : 6000001 ≤ t) (i : ℕ) :
    invPower t (i+2)+8*invPower t (i+2) ≤ invPower t (i+1) := by
  linarith only [invPower_gain big (by omega : i+1 < i+2) (by norm_num : (9:ℝ) ≤ 6000001)]

theorem gap_tiny (big : 6000001 ≤ t) (i : ℕ) : 2*invPower t (i+2) < 1 := by
  linarith only [invPower_tiny big (by omega : 1 ≤ i+2)]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Obtain phase labels and an almost invariant plane from the absence of an earlier trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ Z : Finset (Rot E)}
  {t e i l d q k Q₀ T₀ b : ℕ}

set_option exponentiation.threshold 25000000

open Summand

omit [Nontrivial E] in
theorem Summand.Parameters.control (s : Summand.Parameters t e i (finrank ℝ E) b K₁ h₁ J₁ p₁ z₁)
    (base : Rotations.Shorter.splitAt e+20 ≤ b)
    (sc : ScalarList J K) (z : GapAt t e i Z J)
    (access : CoreAccess Z J (2^(t^695300)) (2^(t^695260)) C) :
    ArcControl E C J K (t^b) (tower t 695270)⁻¹ (tower t 695240)⁻¹ 1 := by
  have h := s.big
  have m := s.lo
  have walk := Summand.core_walk h s.hi
  have bud : CoreBudget E (arcThreshold t e) (tower t 695270)⁻¹ (tower t 695240)⁻¹
      (2^(t^695300)) (2^(t^695260)) (t^b) :=
    ⟨pow_pos (by decide) _,pow_pos (by decide) _,(arcThreshold_pos h e).le,
      arcThreshold_small h (by omega),arcThreshold_few_at base h (by omega) s.high,
      inv_nonneg.mpr (tower_pos _ _).le,Summand.core_room h,s.fraction.1,
      walk.trans (power_one h _),inv_nonneg.mpr (tower_pos _ _).le,
      Summand.core_many h s.hi⟩
  refine ⟨sc,⟨Z,_,_,_,_,access,z,bud⟩,by norm_num,le_rfl,s.basic.1,?_⟩
  have u := s.fraction.2
  unfold power at u
  unfold dR
  linarith only [u,Nat.cast_nonneg (α := ℝ) (t^b)]

theorem Summand.Parameters.plane (s : Summand.Parameters t e i (finrank ℝ E) b K₁ h₁ J₁ p₁ z₁)
    (arc : ArcControl E C J K (t^b) (tower t 695270)⁻¹ (tower t 695240)⁻¹ 1)
    (conjugates : ∀ j ≤ 2^(t^695260), ∀ U ∈ D^j, ∀ W ∈ S, U⁻¹*W*U ∈ C)
    (left : ∀ V ∈ D, J*op V = op V*J)
    (letter : D ⊆ C)
    (diff : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ C)
    (pair : ∀ U ∈ D, ∀ V ∈ D, U⁻¹*V ∈ S)
    (bracket : ∀ U ∈ D, ∀ V ∈ D, (V*U)⁻¹*(U*V) ∈ S) :
    ∃ P : Submodule ℝ E,
      PlaneBounds J K D S C P (t^b) (tower t 695270)⁻¹ (tower t 695200)⁻¹
        (tower t 695240)⁻¹ 1 (tower t 695160)⁻¹ (invPower (t^3000001) 5)
          (wordEps (t^694900)) := by
  have h := s.big
  obtain ⟨P,p⟩ := arc.plane conjugates (Summand.core_many h s.hi) (invPower_pos h 3000005)
    (invPower_one h _) s.cut.1 s.cut.2.1 s.cut.2.2
  refine ⟨P,arc,p,left,letter,diff,pair,bracket,inv_nonneg.mpr (tower_pos _ _).le,
    (invPower_pos (by exact h.trans (Nat.le_self_pow (by decide : 3000001 ≠ 0) _)) _).le,
    inv_nonneg.mpr (tower_pos _ _).le,s.basic.2,?_⟩
  have u := tower_fraction h (by decide : 3 < 695160) (by decide : 694900 < 695160)
    (tower_up h 3 (by decide) (by norm_num : (8:ℝ) ≤ 80000))
  have v := tower_fraction h (by decide : 3 < 695200) (by decide : 694900 < 695200)
    (tower_up h 3 (by decide) (by norm_num : (2:ℝ) ≤ 80000))
  change _ ≤ (tower t 694900)⁻¹
  linarith only [u,v]

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Length arithmetic on words in translated conjugators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Summand

set_option exponentiation.threshold 25000000
variable {t e i l d q k a b c r j u h : ℕ} {x y z : ℝ}


def horizon (t : ℕ) : ℕ := 2^(t^695360)

theorem length (big : 6000001 ≤ t) :
    (2^(t^694900))*(2^(t^695280))*(2^(t^695260))*(2*2^(t^695300)) ≤ horizon t := by
  have x := radix_product big (by decide : 694900 < 695281) (by decide : 695280 < 695281)
  have y := tower_times big x (le_refl (tower t 695260)) (by decide : 695281 < 695282)
    (by decide) (tower_pos _ _).le
  have z := tower_times big (tower_up big 3 (by decide) (by norm_num : (2:ℝ) ≤ 80000))
    (le_refl (tower t 695300)) (by decide : 3 < 695301) (by decide) (tower_pos _ _).le
  have w := tower_times big y z (by decide : 695282 < 695360) (by decide)
    (mul_nonneg (by norm_num) (tower_pos _ _).le)
  unfold tower at w
  unfold horizon
  exact_mod_cast w

theorem depth (big : 6000001 ≤ t) :
    2^(t^694900)*4*2 ≤ horizon t := by
  have one : 1 ≤ 2^(t^695260) := one_le_pow₀ (by decide)
  have four : 4 ≤ 2^(t^695280) := by
    apply le_trans (by decide : 4 ≤ 2^(2:ℕ))
    exact Nat.pow_le_pow_right (by decide) ((by omega : 2 ≤ t).trans
      (Nat.le_self_pow (by decide) _))
  have two : 2 ≤ 2*2^(t^695300) := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  exact (Nat.mul_le_mul ((Nat.mul_le_mul_left _ four).trans
    (Nat.le_mul_of_pos_right _ one)) two).trans (length big)

theorem grow (big : 6000001 ≤ t) (x : j ≤ 2^(t^695260)) :
    j+4+j ≤ 2^(t^695280) := by
  have u := tower_times big (tower_up big 3 (by decide) (by norm_num : (6:ℝ) ≤ 80000))
    (le_refl (tower t 695260)) (by decide : 3 < 695280) (by decide) (tower_pos _ _).le
  have v : 6*2^(t^695260) ≤ 2^(t^695280) := by unfold tower at u;exact_mod_cast u
  have h : 0 < (2:ℕ)^(t^695260) := pow_pos (by decide) _
  omega

theorem horizon_le (big : 6000001 ≤ t) : horizon t ≤ arcLength t := by
  unfold horizon arcLength
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Word inclusions in the three symmetric envelopes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ Z : Finset (Rot E)}
  {t e i l d q k Q₀ T₀ b : ℕ}

set_option exponentiation.threshold 25000000

open Summand

variable {A₀ : Finset (Rot E)}

namespace Summand

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem diff (sym : D⁻¹ = D) (x : U ∈ D) (y : V ∈ D) : U⁻¹*V ∈ D^2 := by
  have v : U⁻¹ ∈ D⁻¹ := Finset.mem_inv.mpr ⟨U,x,rfl⟩
  rw [sym] at v
  rw [sq]
  exact mul_mem_mul v y

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem bracket (sym : D⁻¹ = D) (x : U ∈ D) (y : V ∈ D) :
    (V*U)⁻¹*(U*V) ∈ D^4 := by
  rw [show 4 = 2+2 from rfl,pow_add]
  exact mul_mem_mul (word_inv sym (by rw [sq];exact mul_mem_mul y x))
    (by rw [sq];exact mul_mem_mul x y)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem orbit (one : 1 ∈ D) (sym : D⁻¹ = D) (w : W ∈ D)
    (x : U ∈ D) (y : V ∈ D) (le : 6 ≤ k) :
    (turn W U)⁻¹*turn W V ∈ D^k := by
  have s : ∀ X ∈ D, turn W X ∈ D^3 := fun _ u =>
    turn_word (m := 1) (n := 1) sym (by rwa [pow_one]) (by rwa [pow_one])
  refine pow_subset_pow_right one le ?_
  rw [show 6 = 3+3 from rfl,pow_add]
  exact mul_mem_mul (word_inv sym (s _ x)) (s _ y)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem conjugates (big : 6000001 ≤ t) (one : 1 ∈ D) (sym : D⁻¹ = D)
    (x : j ≤ 2^(t^695260)) (u : U ∈ D^j) (w : W ∈ D^4) :
    U⁻¹*W*U ∈ D^(2^(t^695280)) := by
  refine pow_subset_pow_right one (grow big x) ?_
  rw [pow_add,pow_add]
  exact mul_mem_mul (mul_mem_mul (word_inv sym u) w) u

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem access (big : 6000001 ≤ t) (one : 1 ∈ T)
    (left : ∀ j, ∀ V ∈ T^j, Commute J (op V)) :
    CoreAccess (T^horizon t) J (2^(t^695300)) (2^(t^695260))
      ((T^(2^(t^694900)))^(2^(t^695280))) := by
  intro j hj U u
  rw [← pow_mul,← pow_mul,← mul_assoc] at u
  refine ⟨left _ _ u,?_⟩
  intro k hk
  rw [one_mul] at hk
  have v := pow_mem_pow (n := k) u
  rw [← pow_mul] at v
  exact pow_subset_pow_right one
    ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) hk).trans (length big)) v

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! The same trace gap precludes a restart in the word envelope used after induction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ Z : Finset (Rot E)}
  {t e i l d q k Q₀ T₀ b : ℕ}

set_option exponentiation.threshold 25000000

open Summand

variable {A₀ : Finset (Rot E)}

namespace Summand

omit [Nontrivial E] in
theorem no_start (big : 6000001 ≤ t) (span : Rotations.Shorter.splitAt e+2*i+220 ≤ e)
    (one : 1 ∈ T) (level : 20 ≤ i)
    (none : GapAt t e i (T^horizon t) J) :
    ¬ HigherStart t (i-3) J ((T^(2^(t^694900)))^4) := by
  have tight : arcThreshold t e ^ 2 < invPower t ((i-3+4+100)+(i-3+4+100)) := by
    rw [arcThreshold,sq,invPower_mul]
    exact (lt_mul_of_one_lt_left (invPower_pos big _) (by norm_num : (1:ℝ) < 2)).trans_le
      (invPower_gain big (by omega) (by norm_num))
  have room := depth big
  rintro (⟨V,v,hi,d⟩|⟨V,v,y,u⟩)
  · rw [← pow_mul,← pow_mul,← mul_assoc] at v
    exact tight.not_ge (d.trans (none.upper V (pow_subset_pow_right one room v) hi))
  rw [← pow_mul] at v
  have m := pow_subset_pow_right one (show 2^(t^694900)*4 ≤ horizon t by omega) v
  have f := (y.trans (Complex.abs_re_le_norm (ctau J (op V)))).trans (none.lower V m u)
  exact ((lt_mul_of_one_lt_left (invPower_pos big (i+2))
    (by norm_num : (1:ℝ) < 2)).trans_le
      (invPower_gain big (by omega : (i-3)+4 < i+2) (by norm_num))).not_ge f

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end

/-! Set up the plane uniformly over one gap before partitioning the conjugators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Shorter
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {K₁ h₁ J₁ p₁ z₁ : ℕ}

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}


variable [Nontrivial E] [DecidableEq (Rot E)] {a₀ b₀ Z : Finset (Rot E)}
  {t e i l d q k Q₀ T₀ b : ℕ}

set_option exponentiation.threshold 25000000

open Summand

variable {A₀ : Finset (Rot E)}

namespace Summand


omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem inclusion (one : 1 ∈ T) (p : 0 < k) : T ⊆ T^k := by
  intro X x
  exact pow_subset_pow_right one (show 1 ≤ k from p) (by rwa [pow_one])

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem six (big : 6000001 ≤ t) : 6 ≤ (2:ℕ)^(t^695280) := by
  have h := grow big (show 1 ≤ (2:ℕ)^(t^695260) from one_le_pow₀ (by decide))
  omega

theorem Parameters.plane_of_control (s : Parameters t e i (finrank ℝ E) b K₁ h₁ J₁ p₁ z₁)
    (arc : ArcControl E (D^(2^(t^695280))) J K (t^b) (tower t 695270)⁻¹ (tower t 695240)⁻¹ 1)
    (u : 1 ∈ D) (v : D⁻¹ = D) (left : ∀ V ∈ D, Commute J (op V)) :
    ∃ P : Submodule ℝ E,
      PlaneBounds J K D (D^4) (D^(2^(t^695280))) P (t^b) (tower t 695270)⁻¹ (tower t 695200)⁻¹
        (tower t 695240)⁻¹ 1 (tower t 695160)⁻¹ (invPower (t^3000001) 5)
          (wordEps (t^694900)) := by
  have h := six s.big
  exact s.plane (D := D) (S := D^4) arc
    (fun _ j _ a _ w => conjugates s.big u v j a w)
    (fun _ m => left _ m) (inclusion u (by omega))
    (fun _ x _ y => pow_subset_pow_right u (by omega) (diff v x y))
    (fun _ x _ y => pow_subset_pow_right u (by decide) (diff v x y))
    (fun _ x _ y => bracket v x y)

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem symmetric_powers (sym : T⁻¹ = T) (n : ℕ) : (T^n)⁻¹ = T^n := by
  rw [← inv_pow,sym]

theorem Parameters.envelope (s : Parameters t e i (finrank ℝ E) b K₁ h₁ J₁ p₁ z₁)
    (base : Rotations.Shorter.splitAt e+20 ≤ b)
    (one : 1 ∈ T) (sym : T⁻¹ = T) (left : ∀ j, ∀ V ∈ T^j, Commute J (op V))
    (sc : ScalarList J K) (z : GapAt t e i (T^horizon t) J) :
    let F := T^(2^(t^694900))
    ∃ P : Submodule ℝ E,
      PlaneBounds J K F (F^4) (F^(2^(t^695280))) P (t^b) (tower t 695270)⁻¹ (tower t 695200)⁻¹
        (tower t 695240)⁻¹ 1 (tower t 695160)⁻¹ (invPower (t^3000001) 5)
          (wordEps (t^694900)) := by
  exact s.plane_of_control (D := T^(2^(t^694900)))
    (s.control base sc z (access s.big one left)) (one_mem_pow one)
    (symmetric_powers sym _) (left _)

end Summand

end Sketch
end BGT.Gap.Power.Rotations.Shorter
end
