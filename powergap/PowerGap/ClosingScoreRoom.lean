/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PowerGap.ClosingCircleDeficit
public import PowerGap.ClosingCountingBlock
public import PowerGap.ClosingGapImages
public import PowerGap.ClosingPaymentChoices
public import PowerGap.ClosingScreenRank
public import PowerGap.ClosingSmallInitial
public import PowerGap.ClosingSphericalCode
public import PowerGap.ClosingWordTest
public import PowerGap.PilotPrelude

/-! One enlarged ball suffices for all the original pairs, conjugating pairs and subsequent restart candidates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

def gapSpan (t q n : ℕ) :=
  2 * orbitLength t q n * (openingPowers t * (2*arcLength t))

theorem gap_wide (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ n) :
    2*orbitLength t q j ≤ gapSpan t q n := by
  refine (Nat.mul_le_mul_left 2 (length_mono t q step)).trans (Nat.le_mul_of_pos_right _ ?_)
  exact Nat.mul_pos (by unfold openingPowers; exact pow_pos (by omega) _)
    (Nat.mul_pos (by decide) (arcLength_pos t))

theorem Ready.gap_safe (p : Ready big i h s₀ R J K)
    (w : V ∈ (relatives s₀ R)^m) (le : m ≤ 2*orbitLength t q n) :
    SafePair t ((relatives s₀ R)^gapSpan t q n) J V := by
  refine ⟨word_central p.left w,?_⟩
  intro n high
  have x : V^n ∈ ((relatives s₀ R)^m)^n := pow_mem_pow w
  rw [← pow_mul] at x
  exact pow_subset_pow_right (Ready.has_one p) (Nat.mul_le_mul le high) x

theorem Ready.gap_relatives (p : Ready big i h s₀ R J K) (q : ℕ) :
    SafeFamily t ((relatives s₀ R)^gapSpan t q n) J s₀ R := by
  intro X hx Y hy
  have a : (R X)⁻¹ * R Y ∈ (relatives s₀ R)^1 := by
    rw [pow_one]
    exact mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  exact Ready.gap_safe p a (by rw [Nat.one_le_iff_ne_zero]; unfold orbitLength; positivity)

theorem Ready.gap_orbit (p : Ready big i h s₀ R J K) (step : j ≤ n)
    (u : U ∈ (relatives s₀ R)^orbitLength t q j)
    (v : V ∈ (relatives s₀ R)^orbitLength t q j) :
    SafePair t ((relatives s₀ R)^gapSpan t q n) J (U⁻¹*V) := by
  have z := mul_mem_mul (word_inv (relatives_inv _ _) u) v
  rw [← pow_add] at z
  apply Ready.gap_safe p z
  rw [← two_mul]
  exact Nat.mul_le_mul_left _ (length_mono t q step)

theorem gap_wide_twelve (big : 6000001 ≤ t) (q : ℕ) (step : j ≤ n) :
    12*orbitLength t q j ≤ gapSpan t q n := by
  have a : 6 ≤ openingPowers t :=
    le_trans (by omega : 6 ≤ t) (Nat.le_self_pow (by decide : 505863 ≠ 0) _)
  have b := a.trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide : 0 < 2) (arcLength_pos t)))
  rw [show 12*orbitLength t q j = 2*orbitLength t q j*6 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q step)) b

theorem gap_base (big : 6000001 ≤ t) (q : ℕ) : q+1 ≤ gapSpan t q n := by
  have x : q+1 ≤ orbitLength t q 0 := by simpa using orbit_poly big q 0 0 (by decide)
  have r := gap_wide_twelve big q (Nat.zero_le n)
  omega

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Both the individual powers used in the minor and the products used in the common-subspace argument fit in the same ball. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open Submodule
variable {r q k H m n l : ℕ} {ε δ θ η a : ℝ} {P Q : Submodule ℝ E}
 {D C : Finset (Rot E)} {I : Type} {S : Finset I} {R : I → Rot E} {u v : ℂ}

set_option exponentiation.threshold 25000000
variable {t e d j i f : ℕ}

variable {h N L : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)] [Finite I]
  {s : Finset I} {F : Type} {T : Finset F} {Z : F → Rot E}

theorem Ready.common (p : Ready big i h s R J K)
    (short : ∀ x ∈ T, ∀ y ∈ T, (Z x)⁻¹*Z y ∈ (relatives s R)^L)
    (fits : L*(openingPowers t*(2*arcLength t)) ≤ N) :
    Common t ((relatives s R)^N) J T Z := by
  refine ⟨(relatives s R)^L,short,?_⟩
  intro k hk W w
  rw [← pow_mul] at w
  refine ⟨word_central p.left w,?_⟩
  intro n hn
  have x : W^n ∈ ((relatives s R)^(L*k))^n := pow_mem_pow w
  rw [← pow_mul] at x
  refine pow_subset_pow_right (Ready.has_one p) (le_trans ?_ fits) x
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have v := core_lengths (a := openingPowers t-1) big (by decide : 62 ≤ 509861)
  rw [Nat.sub_add_cancel (show 1 ≤ openingPowers t from le_trans (by decide : 1 ≤ 2)
    (openingPowers_two big))] at v
  exact (Nat.mul_le_mul hk hn).trans v

theorem Ready.common_family (p : Ready big i h s R J K)
    (fits : L*(openingPowers t*(2*arcLength t)) ≤ N) (lp : 0 < L) :
    Common t ((relatives s R)^N) J s R := by
  refine Ready.common p ?_ fits
  intro x hx y hy
  apply pow_subset_pow_right (Ready.has_one p) lp
  rw [pow_one]
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem Ready.common_orbit (p : Ready big i h s R J K) (U : Rot E)
    (fits : (2*L)*(openingPowers t*(2*arcLength t)) ≤ N)
    (inside : C ⊆ (relatives s R)^L) :
    Common t ((relatives s R)^N) J (univ : Finset C) (fun X : C => U⁻¹ * (X:Rot E)) := by
  refine Ready.common p ?_ fits
  intro X _ Y _
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  have z := mul_mem_mul (word_inv (relatives_inv s R) (inside X.property)) (inside Y.property)
  rwa [two_mul,pow_add]

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! The excess block dimension finances the more accurate comparison of the two word balls. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 25000000

variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {law : Law E} {i h q : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a b c D : Finset (Rot E)}

variable {b₀ r₀ z w : ℕ}

def gapCharge (i : ℕ) := 2063499-(i+i+i)

theorem Ready.gap_rank (scale : BlockScale t (finrank ℝ E) e)
    (p : Ready big i h s₀ R J K) (fit : l+2 ≤ 311557)
    (b : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J) :
    2063979+(l+l) ≤ e+1 := by
  let := Ready.nontrivial p
  have arc : ArcScale t e (finrank ℝ E) :=
    ⟨(le_trans (by decide) scale.lo),scale.lower,scale.upto,p.dim⟩
  refine SafeFamily.gap_rank (Ready.gap_relatives p q)
    (Ready.common_family p (L := 2*orbitLength t q n) le_rfl
      (by unfold orbitLength; positivity)) big arc p.units b fit ?_
  refine lt_of_lt_of_le ?_ p.bits
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by omega) (by decide)) finrank_pos)

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! At a high-dimensional scalar block the conjugacy mesh estimate uses the shorter-parameter inductive hypothesis. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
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


variable {I : Type} [Finite I] {s₀ : Finset I} {R : I → Rot E}
  {i h q t e : ℕ} {big : 6000001 ≤ t} [DecidableEq (Rot E)]
  {a₀ b₀ Z : Finset (Rot E)}

set_option exponentiation.threshold 25000000

theorem Ready.high_gap (p : Ready big i h s₀ R J K)
    (fund : LocalPayment t (e-h₁) (h₁+4-l) (e+J₁-l))
    (s : Summand.Parameters t e l (finrank ℝ E) (Rotations.Closing.splitAt e+25) K₁ h₁ J₁ p₁ z₁)
    (span : Rotations.Closing.splitAt e+2*l+220 ≤ e)
    (jw : j ≤ n) (none : GapAt t e l ((relatives s₀ R)^gapSpan t q n) J)
    (y : W ∈ (relatives s₀ R)^orbitLength t q j)
    (light : PairAllowance (t^K₁) W p₁)
    (mesh : Mesh J ((relatives s₀ R)^orbitLength t q j) a₀)
    (msh : Mesh J (a₀.image (turn W)) b₀) :
    a₀.card ≤ 2^(finrank ℝ E*t^(z₁))*b₀.card := by
  let := Ready.nontrivial p
  let A := (relatives s₀ R)^orbitLength t q j
  have u : 1 ∈ A := one_mem_pow (Ready.has_one p)
  have v : A⁻¹ = A := by unfold A; rw [← inv_pow,relatives_inv]
  have left : ∀ k, ∀ V ∈ (A^2)^k, Commute J (op V) := by
    intro k V x
    unfold A at x
    rw [← pow_mul,← pow_mul] at x
    exact word_central p.left x
  have w : (A^2)^Summand.horizon t ⊆ (relatives s₀ R)^gapSpan t q n := by
    unfold A
    rw [← pow_mul,← pow_mul,← mul_assoc,mul_comm (orbitLength t q j)]
    apply pow_subset_pow_right (Ready.has_one p)
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_mono t q jw))
    have z : 1 ≤ openingPowers t := by have := openingPowers_two big;omega
    exact (Summand.horizon_le big).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_left _ z))
  exact s.count (by omega) span (divisorBase_log.trans p.scale) primeCutoff_large
    fund
    u v left p.units (none.subset w) y light mesh msh

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Payment for restricted summands at the first and subsequent orbit windows. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 50000000
set_option maxHeartbeats 1500000

variable {t d e i v : ℕ}

theorem window_split (lo : 2063995 ≤ e) :
    2*Rotations.Closing.splitAt e ≤ e + 2061004 := by
  rw [splitAt_eq]
  omega

theorem window_length {K : ℕ} (hi : e ≤ 3000001) (lo : 2491000 ≤ e)
    (len : K = 2*min 254750 (max 1700 ((e-2061199)/2))) :
    e ≤ K+2490601 ∧ K+2061199 ≤ e := by
  omega

theorem early_payment {χ : ℕ} (pilot : NestedScale t) (two : RangeTwoScale t) (three : RangeThreeScale t) (big : 6000001 ≤ t)
    (scale : BlockScale t d e) (cap : d ≤ t^3000001)
    (lo : openIndex e+2 ≤ v) (hi : v ≤ 468016) (sharp : 2*v+2063999 ≤ e+34)
    (floor : openIndex e ≤ χ) (enough : min (v-2) 477000 ≤ χ) (capχ : χ ≤ v) :
    LocalPayment t (e-(min (2*v) 505800-350)) (min (2*v) 505800-350+4-openIndex e)
      (e+(2063499+openIndex e+χ-2*v)-openIndex e) ∧
    Summand.Parameters t e (openIndex e) d (Rotations.Closing.splitAt e+25) (min (2*v) 505800)
      (min (2*v) 505800-350) (2063499+openIndex e+χ-2*v) (t^316) (χ+2063599-2*v) := by
  have top := scale.hi
  have first : 1000 ≤ openIndex e := by unfold openIndex; omega
  have last : openIndex e ≤ 311550 := by unfold openIndex; omega
  have edge : e ≤ 2491003 + 3*openIndex e ∨ 311500 = openIndex e := by unfold openIndex; omega
  have up := scale.upto
  constructor
  · by_cases cut0 : e-(min (2*v) 505800-350) ≤ 2516400
    · apply pilot_payment pilot big <;> omega
    by_cases cut1 : e-(min (2*v) 505800-350) ≤ 2650400
    · apply range_two_payment two big <;> omega
    · apply range_three_payment three big <;> omega
  refine ⟨big,by omega,scale.lower,up,cap,by omega,by omega,?_,by omega,?_,by omega,?_⟩
  · have sp := window_split scale.lo
    omega
  · refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 384 ≤ t) up)) ?_
    rw [← pow_succ',← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · omega

theorem ordinary_payment (pilot : NestedScale t)
    (big : 6000001 ≤ t) (scale : BlockScale t d e) (cap : d ≤ t^3000001)
    (high : 2491000 ≤ e) (lo : 20 ≤ i) (last : i ≤ 311557)
    (edge : 2*i ≤ max 2016 (2*((e-2491000)/3)+30)) :
    LocalPayment t (e-(powerLength t d-150)) (powerLength t d-150+4-i)
      (e+(2063489-2*i)-i) ∧
    Summand.Parameters t e i d (Rotations.Closing.splitAt e+25) (powerLength t d)
      (powerLength t d-150) (2063489-2*i) 1 (gapCharge i) := by
  have top := scale.hi
  have up := scale.upto
  have len : powerLength t d = 2*min 254750 (max 1700 ((e-2061199)/2)) := by
    rw [powerLength, scale.log_eq]
  generalize powerLength t d = K at len ⊢
  obtain ⟨kmin,kmax⟩ := window_length top high len
  have ec : 3*i+2487900 ≤ e := by omega
  have km : K ≤ 509500 := by omega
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

theorem window_edge (scale : BlockScale t d e) (wide : 2065900 ≤ e)
    (edge : 2*i ≤ max 2016 (2*((e-2491000)/3)+30)) :
    Rotations.Closing.splitAt e + 2*i+220 ≤ e := by
  have top := scale.hi
  have base := scale.lo
  rw [splitAt_eq]
  omega

end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! An explicit power bound for each local factor in the divisor count. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

private theorem pow_step {x y u p : ℕ} (pos : 0 < u)
    (step : (u+1)^14 ≤ u^14*p) (lo : u ≤ x) (n : x^14 ≤ y) :
    (x+1)^14 ≤ y*p := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < u^14)
  calc
    _ = (u*(x+1))^14 := (mul_pow _ _ _).symm
    _ ≤ ((u+1)*x)^14 := Nat.pow_le_pow_left (by rw [mul_add,add_mul]; omega) _
    _ = (u+1)^14*x^14 := mul_pow _ _ _
    _ ≤ u^14*p*y := Nat.mul_le_mul step n
    _ = _ := by rw [mul_assoc,mul_comm p]

private theorem low_factor {p : ℕ} (hp : 2 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ 2^70*p^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    by_cases h : v+2 ≤ 32
    · exact (Nat.pow_le_pow_left h 14).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    rw [pow_succ p,← mul_assoc]
    exact pow_step (u := 32) (by decide)
      (le_trans (by decide : 33^14 ≤ (32:ℕ)^14*2) (Nat.mul_le_mul_left _ hp))
      (by omega) ih

private theorem mid_factor {p : ℕ} (hp : 512 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ 2^5*p^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rcases v with _|v
    · rw [pow_one]
      exact (le_refl ((2:ℕ)^14)).trans (Nat.mul_le_mul_left (2^5) hp)
    rw [pow_succ p,← mul_assoc]
    exact pow_step (u := 2) (by decide)
      (le_trans (by decide : 3^14 ≤ (2:ℕ)^14*512) (Nat.mul_le_mul_left _ hp))
      (by omega) ih

private theorem high_factor {p : ℕ} (hp : 16384 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ p^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ p]
    exact pow_step (u := 1) (by decide) (by simpa using hp) (by omega) ih

theorem divisor_factor {p : ℕ} (hp : 2 ≤ p) (v : ℕ) :
    (v+1)^14 ≤ ((if p < 512 then 2^70 else 1) *
     (if p < 16384 then 2^5 else 1))*p^v := by
  split
  · split
    · exact (low_factor hp v).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide)))
    · omega
  · split
    · rw [one_mul]
      exact mid_factor (by omega) v
    · rw [one_mul,one_mul]
      exact high_factor (by omega) v

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Charging every common divisor to the multiples of that divisor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

theorem gcd_charge {q j r : ℕ} (hq : 0 < q) (hr : 0 < r) (div : q ∣ j*r) :
    q ≤ q.gcd j*r := by
  have h : q ∣ Nat.gcd (q*r) (j*r) := Nat.dvd_gcd (dvd_mul_right _ _) div
  rw [Nat.gcd_mul_right] at h
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left j hq) hr) h

theorem gcd_total {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ∑ j ∈ range M, q.gcd (j+1) ≤ q.divisors.card*M := by
  calc
    _ ≤ ∑ j ∈ range M, ∑ r ∈ q.divisors, if r ∣ j+1 then r else 0 := by
      refine sum_le_sum (fun j _ => ?_)
      have d := Nat.gcd_dvd_right q (j+1)
      have a : q.gcd (j+1) ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩
      exact (ite_eq_left d : (if q.gcd (j+1) ∣ j+1 then q.gcd (j+1) else 0) = _).symm.le.trans
        (single_le_sum (f := fun r => if r ∣ j+1 then r else 0) (fun _ _ => Nat.zero_le _) a)
    _ ≤ ∑ _ ∈ q.divisors, M := by
      rw [sum_comm]
      refine sum_le_sum fun r _ => ?_
      rw [← sum_filter,sum_const, Nat.card_multiples,smul_eq_mul,mul_comm]
      apply Nat.mul_div_le
    _ = _ := by rw [sum_const,smul_eq_mul]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! The average gcd loss remains small when the order exceeds the cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000

private theorem prod_restrict (S : Finset ℕ) (m a : ℕ) :
    (∏ p ∈ S, if p < m then 2^a else (1:ℕ)) ≤ 2^(a*m) := by
  have h : S.filter (· < m) ⊆ range m := by
    intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  rw [← prod_filter,prod_const,← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (by simpa using card_le_card h))

theorem divisor_power {q : ℕ} (hq : q ≠ 0) :
    q.divisors.card^14 ≤ 2^117760*q := by
  rw [Nat.card_divisors hq,← prod_pow]
  refine (prod_le_prod (f := fun p => (q.factorization p+1)^14) (s := q.primeFactors)
      (fun p hp => divisor_factor (Nat.prime_of_mem_primeFactors hp).two_le _)).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hq]
  apply Nat.mul_le_mul_right
  have u := Nat.mul_le_mul (prod_restrict q.primeFactors 512 70)
    (prod_restrict q.primeFactors 16384 5)
  rw [← pow_add] at u
  exact u

theorem divisor_price {t q r : ℕ} (big : 6000001 ≤ t)
    (hq : 0 < q) (le : r ≤ q) (cap : r ≤ t^63800) :
    r*q.divisors.card ≤ t^5000*q := by
  have c : (2:ℕ)^117760 ≤ t^6200 := calc
    _ ≤ (2:ℕ)^(19*6200) := Nat.pow_le_pow_right (by decide) (by decide : 117760 ≤ 19*6200)
    _ ≤ _ := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (le_trans (by decide : (2:ℕ)^19 ≤ 6000001) big) _
  apply le_of_pow_le_pow_left₀ (by decide : (14:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ (r*q^13)*(2^117760*q) := Nat.mul_le_mul (by
      rw [pow_succ' r 13]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) (divisor_power hq.ne')
    _ ≤ (t^63800*q^13)*(t^6200*q) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_right _ c)
    _ = _ := by rw [mul_mul_mul_comm,← pow_add,← pow_succ,← pow_mul]

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! Bounding the second moment of the powers at a stable weighted trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000

theorem weighted_divisor_limit {t q r : ℕ} (base : divisorBase ≤ t)
    (hq : 0 < q) (le : r ≤ q) (cap : r ≤ t^505862) :
    r*q.divisors.card ≤ t^311*q := by
  have big := divisorBase_start.trans base
  have scale : 2^primeCutoff ≤ t :=
    (Nat.le_add_left _ 6000001).trans (divisorBase_eq.ge.trans base)
  have c : (2:ℕ)^(48744*primeCutoff) ≤ t^757420 := by
    rw [mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left scale 48744).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply le_of_pow_le_pow_left₀ (by decide : (4062:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ (r*q^4061)*(2^(48744*primeCutoff)*q) := Nat.mul_le_mul (by
      rw [pow_succ' r 4061]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) (divisor_degree hq.ne')
    _ ≤ (t^505862*q^4061)*(t^757420*q) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_right _ c)
    _ = _ := by rw [mul_mul_mul_comm,← pow_add,← pow_succ,← pow_mul]


variable {M q r t : ℕ} {a b : ℝ}

private theorem weighted_step {j s : ℕ}
    (rr : r ≤ M) (h : q ∣ (j+1)*s ∨ s = M)
    (sp : 0 < s) (qp : 0 < q) (hp : 0 ≤ a) (bp : 0 ≤ b)
    (step : s*b ≤ r*a) :
    q*b ≤ ((q:ℝ)+r*(q.gcd (j+1):ℝ))*a := by
  rw [add_mul]
  rcases h with h|hs
  · have z := gcd_charge qp sp h
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have z' : (q:ℝ) ≤ q.gcd (j+1)*(s:ℝ) := by exact_mod_cast z
    calc
      _ ≤ (q.gcd (j+1)*(s:ℝ))*b := mul_le_mul_of_nonneg_right z' bp
      _ ≤ _ := by
        rw [mul_assoc,mul_comm (r:ℝ),mul_assoc]
        exact mul_le_mul_of_nonneg_left step (by positivity)
  · subst M
    apply le_add_of_le_of_nonneg _ (by positivity)
    have h' : (r:ℝ) ≤ s := by exact_mod_cast rr
    have l := step.trans (mul_le_mul_of_nonneg_right h' hp)
    exact mul_le_mul_of_nonneg_left
      (le_of_mul_le_mul_left l (by exact_mod_cast sp : (0:ℝ) < s)) (by positivity)

set_option exponentiation.threshold 25000000

theorem weighted_total {L : ℕ} {W : ℕ → ℝ} {S : ℕ → ℕ} (big : 6000001 ≤ t) (scale : divisorBase ≤ t)
    (qp : 0 < q) (rq : r ≤ q) (rm : r ≤ M) (cap : r ≤ t^505862)
    (hp : 0 ≤ a) (wp : ∀ j ∈ range L, 0 ≤ W j)
    (sp : ∀ j ∈ range L, 0 < S j)
    (order : ∀ j ∈ range L, q ∣ (j+1)*S j ∨ S j = M)
    (gain : ∀ j ∈ range L, (S j:ℝ)*W j ≤ (r:ℝ)*(t*a)) :
    ∑ j ∈ range L, W j ≤ (L:ℝ)*((t:ℝ)^313*a) := by
  have tp : (2:ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have tp' : (1:ℝ) ≤ t := one_le_two.trans tp
  have t1 : (1:ℝ) ≤ (t:ℝ)^311 := one_le_pow₀ tp'
  have charge : 1+(t:ℝ)^311 ≤ (t:ℝ)^312 := by
    rw [show (312:ℕ) = 311+1 from rfl,pow_succ _ 311]
    exact (add_le_add_left t1 _).trans (by rw [← mul_two]; gcongr)
  have gc : ∑ j ∈ range L, (q.gcd (j+1):ℝ) ≤ q.divisors.card*(L:ℝ) := by
    exact_mod_cast gcd_total qp L
  have pr : (r:ℝ)*q.divisors.card ≤ (t:ℝ)^311*q := by
    exact_mod_cast weighted_divisor_limit scale qp rq cap
  apply le_of_mul_le_mul_left _ (by exact_mod_cast qp : (0:ℝ) < q)
  rw [mul_sum]
  refine (sum_le_sum fun j h => weighted_step rm (order j h)
    (sp j h) qp (mul_nonneg (by positivity) hp) (wp j h) (gain j h)).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  calc
    _ ≤ ((L:ℝ)*q+r*(q.divisors.card*(L:ℝ)))*(t*a) := by gcongr
    _ = ((L:ℝ)*q+(r*q.divisors.card:ℝ)*L)*(t*a) := by rw [mul_assoc (r:ℝ)]
    _ ≤ ((L:ℝ)*q+((t:ℝ)^311*q)*L)*(t*a) := by gcongr
    _ = (q:ℝ)*L*(1+(t:ℝ)^311)*(t*a) := by ring
    _ ≤ (q:ℝ)*L*(t:ℝ)^312*(t*a) := by gcongr
    _ = _ := by rw [show (313:ℕ) = 312+1 from rfl,pow_succ _ 312]; ring

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! A least positive order with a cutoff, for a local predicate closed under subtraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {M L : ℕ} {A : ℕ → Prop}

def orderSet (A : ℕ → Prop) (M : ℕ) : Finset ℕ :=
  insert M ((Icc 1 M).filter A)

def clipped (A : ℕ → Prop) (M : ℕ) : ℕ :=
  (orderSet A M).min' ⟨M,mem_insert_self _ _⟩

theorem clipped_mem : clipped A M = M ∨ (0 < clipped A M ∧ clipped A M ≤ M) ∧ A (clipped A M) := by
  have h : clipped A M ∈ orderSet A M := min'_mem _ _
  simpa [orderSet, Nat.succ_le_iff] using h

theorem clipped_pos (A : ℕ → Prop) (h : 0 < M) : 0 < clipped A M := by
  rcases (clipped_mem (A := A) (M := M)) with x|x
  · exact h.trans_eq x.symm
  exact x.1.1

theorem clipped_le (A : ℕ → Prop) (M : ℕ) : clipped A M ≤ M :=
  min'_le _ _ (mem_insert_self _ _)

theorem clipped_min {k : ℕ} (pos : 0 < k) (high : A k) :
    clipped A M ≤ k := by
  rcases le_total M k with l|l
  · exact (clipped_le A _).trans l
  exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,l⟩,high⟩))

theorem clipped_dvd (mp : 0 < M) (step : ∀ i ≤ M, ∀ j < i, A i → A j → A (i-j))
    {k : ℕ} (kp : 0 < k) (km : k ≤ M) (hk : A k) :
    clipped A M ∣ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have le : clipped A M ≤ k := clipped_min kp hk
    rcases le.eq_or_lt with e|l
    · exact dvd_of_eq e
    have p : 0 < clipped A M := clipped_pos A mp
    have h : A (clipped A M) :=
      (clipped_mem.resolve_left (show clipped A M ≠ M by omega)).2
    have a := ih (k-clipped A M) (by omega) (by omega) (by omega) (step k km _ l hk h)
    have g := dvd_add a (dvd_refl _)
    rwa [Nat.sub_add_cancel le] at g

theorem clipped_orders (mp : 0 < M)
    (step : ∀ i ≤ M*M, ∀ j < i, A i → A j → A (i-j)) :
    ∃ q, 0 < q ∧ clipped A M ≤ q ∧
      ∀ j < M, q ∣ (j+1)*clipped (fun i => A ((j+1)*i)) M ∨
        clipped (fun i => A ((j+1)*i)) M = M := by
  have a := Nat.mul_pos mp mp
  refine ⟨clipped A (M*M),clipped_pos A a,?_,?_⟩
  · rcases (clipped_mem (M := M*M) (A := A)) with h|h
    · rw [h]
      exact (clipped_le A M).trans (Nat.le_mul_of_pos_right _ mp)
    exact clipped_min h.1.1 h.2
  intro j hj
  rcases (clipped_mem (M := M) (A := fun i => A ((j+1)*i))) with h|h
  · exact Or.inr h
  exact Or.inl (clipped_dvd a step (by exact Nat.mul_pos (Nat.succ_pos _) h.1.1)
    (Nat.mul_le_mul hj h.1.2) h.2)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! A stable order-weighted trace controls the mean square on every shorter interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}

def localOrder (A : ℕ → Prop) (M k : ℕ) := clipped (fun i => A (k*i)) M

def quality (A : ℕ → Prop) (W : ℕ → ℝ) (M k : ℕ) :=
  (localOrder A M k:ℝ)*(W k)^2

theorem local_bound (A : ℕ → Prop) (M k : ℕ) : localOrder A M k ≤ M :=
  clipped_le _ _

theorem local_clear {k j : ℕ} (jp : 0 < j) (low : j < localOrder A M k) :
    ¬ A (k*j) := fun h => low.not_ge (clipped_min (A := fun i => A (k*i)) jp h)

theorem initial_order (clear : ∀ j, 0 < j → j ≤ M → ¬ A j) : localOrder A M 1 = M := by
  rcases (clipped_mem (A := fun i => A (1*i)) (M := M)) with a|a
  · exact a
  exact False.elim ((clear _ a.1.1 a.1.2) (by simpa using a.2))

theorem quality_le (A : ℕ → Prop) (W : ℕ → ℝ) (M k : ℕ)
    (l : 0 ≤ W k) (p : W k ≤ 1) : quality A W M k ≤ M := by
  have u : W k ^ 2 ≤ 1 := pow_le_one₀ l p
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) u).trans
    (by exact_mod_cast local_bound A M k)

theorem stable_powers (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (mp : 0 < M) (ms : M ≤ t^505862)
    {k L : ℕ} (le : L ≤ M)
    (step : ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (gain : ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k) :
    ∑ j ∈ range L, W (k*(j+1))^2 ≤ (L:ℝ)*((t:ℝ)^313*(W k)^2) := by
  obtain ⟨q,qp,rq,div⟩ := clipped_orders (A := fun i => A (k*i)) mp step
  refine weighted_total (S := fun j => localOrder A M (k*(j+1))) big scale qp rq
    (local_bound A M k) ((local_bound A M k).trans ms) (sq_nonneg _)
    (fun _ _ => sq_nonneg _) (fun _ _ => clipped_pos _ mp) ?_ ?_
  · intro j hj
    simpa only [localOrder,mul_assoc] using div j ((mem_range.mp hj).trans_le le)
  · intro j hj
    have a := gain j ((mem_range.mp hj).trans_le le)
    rw [quality,quality,mul_left_comm (t:ℝ)] at a
    exact a

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! A local maximum along a chain of powers and the integral trace exponent it determines. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M B : ℕ} {f : ℕ → ℝ}

theorem local_maximum (big : 2 ≤ t) (mp : 0 < M)
    (start : 1 < f 1) (cap : ∀ i, f i ≤ (t:ℝ)^B) :
    ∃ k, 0 < k ∧ k ≤ M^B ∧ f 1 ≤ f k ∧
      ∀ j < M, f (k*(j+1)) ≤ (t:ℝ)*f k := by
  have tp : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  by_contra! bad
  have step (i : ℕ) (hi : i ≤ B) :
      ∃ k, 0 < k ∧ k ≤ M^i ∧ f 1 ≤ f k ∧ (t:ℝ)^i < f k := by
    induction i with
    | zero => exact ⟨1,by decide,by simp,le_rfl,by simpa using start⟩
    | succ i ih =>
      obtain ⟨k,p,l,v,u⟩ := ih (by omega)
      obtain ⟨j,hj,z⟩ := bad k p (l.trans (Nat.pow_le_pow_right mp (by omega))) v
      refine ⟨k*(j+1),by positivity,?_,?_,?_⟩
      · rw [pow_succ]
        exact Nat.mul_le_mul l hj
      · exact v.trans ((le_mul_of_one_le_left (by linarith) tp).trans z.le)
      · rw [pow_succ']
        exact (mul_lt_mul_of_pos_left u (by linarith)).trans z
  obtain ⟨k,_,_,_,lt⟩ := step B le_rfl
  exact lt.not_ge (cap k)

theorem choose_exponent {x : ℝ} (tp : 1 ≤ (t:ℝ)) {a b : ℕ}
    (bounds : a ≤ b) (lo : ((t:ℝ)^b)⁻¹ ≤ x) (hi : x ≤ ((t:ℝ)^a)⁻¹) :
    ∃ v, a ≤ v ∧ v ≤ b ∧ ((t:ℝ)^v)⁻¹ ≤ x ∧ x ≤ ((t:ℝ)^(v-1))⁻¹ := by
  let S := (Icc a b).filter (fun i => ((t:ℝ)^i)⁻¹ ≤ x)
  have n : S.Nonempty := ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨bounds,le_rfl⟩,lo⟩⟩
  let v := S.min' n
  have h := mem_filter.mp (show v ∈ S from min'_mem _ _)
  obtain ⟨av,vb⟩ := mem_Icc.mp h.1
  refine ⟨v,av,vb,h.2,?_⟩
  rcases av.eq_or_lt with e|l
  · exact hi.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ tp (show v-1 ≤ a by omega)))
  by_contra! over
  have x : v-1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,over.le⟩
  have : v ≤ v-1 := min'_le _ _ x
  omega

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Closing
end

/-! The interval of tested powers shrinks as the selected trace increases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Closing
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t B v M r : ℕ} {x : ℝ}

theorem score_lower (big : 6000001 ≤ t) (ht : t^(2*B+3) ≤ M)
    (start : ((t:ℝ)^B)⁻¹ ≤ x) :
    (t:ℝ)^3 ≤ (M:ℝ)*x^2 := by
  have p : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have h : (t:ℝ)^(2*B+3) ≤ M := by exact_mod_cast ht
  refine le_trans ?_ (mul_le_mul h (pow_le_pow_left₀ (by positivity) start 2)
    (sq_nonneg _) (by positivity))
  rw [pow_add,mul_comm 2 B,pow_mul,inv_pow]
  field_simp
  exact le_rfl

theorem score_room (big : 6000001 ≤ t) (vp : 0 < v)
    (pos : 0 ≤ x) (hi : x ≤ ((t:ℝ)^(v-1))⁻¹)
    (h : (t:ℝ)^3 ≤ r*x^2) : 2*t^(2*v) < r := by
  have tp : (2:ℝ) < t := by exact_mod_cast (by omega : 2 < t)
  have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos hi 2)
    (by positivity))
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at h'
  have d : 3+(v-1)*2 = 1+2*v := by omega
  rw [← pow_mul,← pow_add,d,pow_add,pow_one] at h'
  have l := (mul_lt_mul_of_pos_right tp (by positivity : (0:ℝ) < (t:ℝ)^(2*v))).trans_le h'
  exact_mod_cast l

theorem weighted_cost (big : 6000001 ≤ t) (vp : 0 < v)
    (pos : 0 ≤ x) (hi : x ≤ ((t:ℝ)^(v-1))⁻¹) :
    ((t^(2*v):ℕ):ℝ)*((t:ℝ)^313*x^2) ≤ (t:ℝ)^315 := by
  have tp : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  rw [Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ pos hi 2) (by positivity)) (by positivity)) ?_
  rw [inv_pow,← pow_mul,← mul_assoc,← pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← pow_add]
  exact pow_le_pow_right₀ tp (by omega)

theorem score_floor (mp : 0 < M) (rm : r ≤ M)
    (pos : 0 ≤ x) (h : (M:ℝ)*(((t:ℝ)^B)⁻¹)^2 ≤ r*x^2) :
    ((t:ℝ)^B)⁻¹ ≤ x := by
  have a := le_of_mul_le_mul_left
    (h.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast rm : (r:ℝ) ≤ M) (sq_nonneg _))) (by positivity)
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) pos a

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Closing
end
