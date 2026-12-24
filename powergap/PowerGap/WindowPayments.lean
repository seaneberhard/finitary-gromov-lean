/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PaymentChoices
public import PowerGap.SummandWindow
public import PowerGap.EarlyBounds

/-! Payment for restricted summands at the first and subsequent orbit windows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 50000000
set_option maxHeartbeats 1500000

variable {t d e i v : ℕ}

theorem window_split (lo : 1512395 ≤ e) :
    2*Rotations.splitAt e ≤ e + 1511504 := by
  rw [splitAt_eq]
  omega

theorem window_length {K : ℕ} (hi : e ≤ 3000001) (lo : 2234500 ≤ e)
    (len : K = 2*min 383015 (max 1700 ((e-1509599)/2))) :
    e ≤ K+2234501 ∧ K+1509599 ≤ e := by
  omega

theorem early_payment {χ : ℕ} (pilot : NestedScale t) (two : RangeTwoScale t) (three : RangeThreeScale t) (four : RangeFourScale t) (five : RangeFiveScale t) (six : RangeSixScale t) (seven : RangeSevenScale t) (big : 6000001 ≤ t)
    (scale : BlockScale t d e) (cap : d ≤ t^3000001)
    (lo : openIndex e+2 ≤ v) (hi : v ≤ 743816) (sharp : 2*v+1512399 ≤ e+34)
    (floor : openIndex e ≤ χ) (enough : min (v-2) 735000 ≤ χ) (capχ : χ ≤ v) :
    LocalPayment t (e-(min (2*v) 762330-350)) (min (2*v) 762330-350+4-openIndex e)
      (e+(1511899+openIndex e+χ-2*v)-openIndex e) ∧
    Summand.Parameters t e (openIndex e) d (Rotations.splitAt e+25) (min (2*v) 762330)
      (min (2*v) 762330-350) (1511899+openIndex e+χ-2*v) (t^316) (χ+1511999-2*v) := by
  have top := scale.hi
  have first : 1000 ≤ openIndex e := by unfold openIndex; omega
  have last : openIndex e ≤ 311550 := by unfold openIndex; omega
  have edge : e ≤ 2234503 + 2*openIndex e ∨ 255000 = openIndex e := by unfold openIndex; omega
  have up := scale.upto
  constructor
  · by_cases short : e-(min (2*v) 762330-350) ≤ 2259800
    · apply pilot_payment pilot big <;> omega
    by_cases mid : e-(min (2*v) 762330-350) ≤ 2300500
    · apply range_two_payment two big <;> omega
    by_cases later : e-(min (2*v) 762330-350) ≤ 2341500
    · apply range_three_payment three big <;> omega
    by_cases tail : e-(min (2*v) 762330-350) ≤ 2379100
    · apply range_four_payment four big <;> omega
    by_cases more : e-(min (2*v) 762330-350) ≤ 2420500
    · apply range_five_payment five big <;> omega
    by_cases extra : e-(min (2*v) 762330-350) ≤ 2455400
    · apply range_six_payment six big <;> omega
    · apply range_seven_payment seven big <;> omega
  refine ⟨big,by omega,scale.lower,up,cap,by omega,by omega,?_,by omega,?_,by omega,?_⟩
  · have sp := window_split scale.lo
    omega
  · refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 384 ≤ t) up)) ?_
    rw [← pow_succ',← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · omega

theorem ordinary_payment (pilot : NestedScale t)
    (big : 6000001 ≤ t) (scale : BlockScale t d e) (cap : d ≤ t^3000001)
    (high : 2234500 ≤ e) (lo : 20 ≤ i) (last : i ≤ 311557)
    (edge : 2*i ≤ min 510030 (max 2016 (e-2234500+30))) :
    LocalPayment t (e-(powerLength t d-150)) (powerLength t d-150+4-i)
      (e+(1511889-2*i)-i) ∧
    Summand.Parameters t e i d (Rotations.splitAt e+25) (powerLength t d)
      (powerLength t d-150) (1511889-2*i) 1 (gapCharge i) := by
  have top := scale.hi
  have up := scale.upto
  have len : powerLength t d = 2*min 383015 (max 1700 ((e-1509599)/2)) := by
    rw [powerLength, scale.log_eq]
  generalize powerLength t d = K at len ⊢
  obtain ⟨kmin,kmax⟩ := window_length top high len
  have ec : 720000 ≤ K ∧ i ≤ 255015 ∧ (K = 766030 ∨ i ≤ 25000) := by
    clear * - high edge len
    omega
  have km : K ≤ 766030 := by omega
  have reserve : i+1000 ≤ K := by omega
  clear edge len
  constructor
  · apply pilot_payment pilot big <;> omega
  refine ⟨big,by omega,scale.lower,up,cap,lo,last,?_,by omega,?_,by omega,?_⟩
  · have sp := window_split scale.lo
    have alt : 2 * Rotations.splitAt e ≤ e+1509399 ∨ 2400000 ≤ e := by
      clear * - high
      rw [splitAt_eq]
      omega
    omega
  · rw [mul_one]
    refine lt_of_le_of_lt (Nat.mul_le_mul (by omega : 384 ≤ t) up) ?_
    rw [← pow_succ',← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · unfold gapCharge; omega

theorem window_edge (scale : BlockScale t d e) (wide : 1514300 ≤ e)
    (edge : 2*i ≤ min 510030 (max 2016 (e-2234500+30))) :
    Rotations.splitAt e + 2*i+220 ≤ e := by
  have r : 2*Rotations.splitAt e ≤ e+1511504 := window_split scale.lo
  have low : Rotations.splitAt e+2236 ≤ e := by clear r edge; rw [splitAt_eq]; omega
  omega

end Sketch
end BGT.Gap.Power.Rotations
