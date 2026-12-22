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

theorem window_split (lo : 1535995 ≤ e) :
    2*Rotations.splitAt e ≤ e + 1533004 := by
  rw [splitAt_eq]
  omega

theorem window_length {K : ℕ} (hi : e ≤ 3000001) (lo : 2206000 ≤ e)
    (len : K = 2*min 398000 (max 1700 ((e-1533199)/2))) :
    e ≤ K+2204101 ∧ K+1533199 ≤ e := by
  omega

theorem early_payment {χ : ℕ} (pilot : NestedScale t) (two : RangeTwoScale t) (three : RangeThreeScale t) (four : RangeFourScale t) (big : 6000001 ≤ t)
    (scale : BlockScale t d e) (cap : d ≤ t^3000001)
    (lo : openIndex e+2 ≤ v) (hi : v ≤ 732016) (sharp : 2*v+1535999 ≤ e+34)
    (floor : openIndex e ≤ χ) (enough : min (v-2) 708000 ≤ χ) (capχ : χ ≤ v) :
    LocalPayment t (e-(min (2*v) 792300-350)) (min (2*v) 792300-350+4-openIndex e)
      (e+(1535499+openIndex e+χ-2*v)-openIndex e) ∧
    Summand.Parameters t e (openIndex e) d (Rotations.splitAt e+25) (min (2*v) 792300)
      (min (2*v) 792300-350) (1535499+openIndex e+χ-2*v) (t^316) (χ+1535599-2*v) := by
  have top := scale.hi
  have first : 1000 ≤ openIndex e := by unfold openIndex; omega
  have last : openIndex e ≤ 311550 := by unfold openIndex; omega
  have edge : e ≤ 2206003 + 3*openIndex e ∨ 311500 = openIndex e := by unfold openIndex; omega
  have up := scale.upto
  constructor
  · by_cases short : e-(min (2*v) 792300-350) ≤ 2258500
    · apply pilot_payment pilot big <;> omega
    by_cases mid : e-(min (2*v) 792300-350) ≤ 2339000
    · apply range_two_payment two big <;> omega
    by_cases later : e-(min (2*v) 792300-350) ≤ 2422500
    · apply range_three_payment three big <;> omega
    · apply range_four_payment four big <;> omega
  refine ⟨big,by omega,scale.lower,up,cap,by omega,by omega,?_,by omega,?_,by omega,?_⟩
  · have sp := window_split scale.lo
    omega
  · refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 384 ≤ t) up)) ?_
    rw [← pow_succ',← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · omega

theorem ordinary_payment (pilot : NestedScale t)
    (big : 6000001 ≤ t) (scale : BlockScale t d e) (cap : d ≤ t^3000001)
    (high : 2206000 ≤ e) (lo : 20 ≤ i) (last : i ≤ 311557)
    (edge : 2*i ≤ max 2016 (2*((e-2206000)/3)+30)) :
    LocalPayment t (e-(powerLength t d-150)) (powerLength t d-150+4-i)
      (e+(1535489-2*i)-i) ∧
    Summand.Parameters t e i d (Rotations.splitAt e+25) (powerLength t d)
      (powerLength t d-150) (1535489-2*i) 1 (gapCharge i) := by
  have top := scale.hi
  have up := scale.upto
  have len : powerLength t d = 2*min 398000 (max 1700 ((e-1533199)/2)) := by
    rw [powerLength, scale.log_eq]
  generalize powerLength t d = K at len ⊢
  obtain ⟨kmin,kmax⟩ := window_length top high len
  have ec : 3*i+2202900 ≤ e := by omega
  have km : K ≤ 796000 := by omega
  have reserve : i+1000 ≤ K := by omega
  clear edge len
  constructor
  · apply pilot_payment pilot big <;> omega
  refine ⟨big,by omega,scale.lower,up,cap,lo,last,?_,by omega,?_,by omega,?_⟩
  · have sp := window_split scale.lo
    omega
  · rw [mul_one]
    refine lt_of_le_of_lt (Nat.mul_le_mul (by omega : 384 ≤ t) up) ?_
    rw [← pow_succ',← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · unfold gapCharge; omega

theorem window_edge (scale : BlockScale t d e) (wide : 1537900 ≤ e)
    (edge : 2*i ≤ max 2016 (2*((e-2206000)/3)+30)) :
    Rotations.splitAt e + 2*i+220 ≤ e := by
  have top := scale.hi
  have base := scale.lo
  rw [splitAt_eq]
  omega

end Sketch
end BGT.Gap.Power.Rotations
