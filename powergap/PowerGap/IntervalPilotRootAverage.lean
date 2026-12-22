/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PowerGap.IntervalPilotMaxPower
public import PowerGap.IntervalPilotRecord
public import PowerGap.PilotPrelude

/-! The interval of tested powers shrinks as the selected trace increases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Clip the trace at the scalar threshold before maximizing the weighted fourth power. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t I B : ℕ} {x : ℝ}

def clipSquare (t I : ℕ) (x : ℝ) := (t:ℝ)^I * min x ((t:ℝ)^I)⁻¹ ^ 2

theorem clip_le (tp : 0 < (t:ℝ)) (p : 0 ≤ x) :
    0 ≤ clipSquare t I x ∧ clipSquare t I x ≤ x := by
  let z := min x ((t:ℝ)^I)⁻¹
  have z0 : 0 ≤ z := le_min p (by positivity)
  have h : z ≤ ((t:ℝ)^I)⁻¹ := min_le_right _ _
  unfold clipSquare
  refine ⟨by positivity,?_⟩
  change (t:ℝ)^I * z^2 ≤ x
  calc
    _ ≤ (t:ℝ)^I * (z * ((t:ℝ)^I)⁻¹) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h z0) (by positivity)
    _ = z := by field_simp
    _ ≤ _ := min_le_left _ _

theorem clip_start (tp : 1 ≤ (t:ℝ)) (le : I ≤ B)
    (start : ((t:ℝ)^B)⁻¹ ≤ x) :
    ((t:ℝ)^(2*B-I))⁻¹ ≤ clipSquare t I x := by
  have p : 0 < (t:ℝ) := zero_lt_one.trans_le tp
  have l := le_min start (inv_anti₀ (pow_pos p I) (pow_le_pow_right₀ tp le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) l 2) (pow_pos p I).le)
  rw [inv_pow,← pow_mul,mul_comm B,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    show (t:ℝ)^(2*B) = (t:ℝ)^((2*B-I)+I) by congr 1; omega,pow_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem clip_floor (tp : 0 < (t:ℝ)) (le : I ≤ B) (p : 0 ≤ x)
    (low : ((t:ℝ)^(2*B-I))⁻¹ ≤ clipSquare t I x) :
    ((t:ℝ)^B)⁻¹ ≤ x := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) p
  apply le_of_mul_le_mul_left _ (pow_pos tp I)
  have u : 0 ≤ min x ((t:ℝ)^I)⁻¹ := le_min p (by positivity)
  refine le_trans ?_ (low.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ u (min_le_left _ _) 2) (pow_pos tp I).le))
  rw [inv_pow,← pow_mul,mul_comm B,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    show (t:ℝ)^(2*B) = (t:ℝ)^((2*B-I)+I) by congr 1; omega,pow_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem root_tail (big : 6000001 ≤ t) {v : ℕ} (vp : 0 < v)
    (pos : 0 ≤ x) (hi : x ≤ ((t:ℝ)^(v-1))⁻¹) :
    ((t^(2*v):ℕ):ℝ)*((t:ℝ)^193*x^2) ≤ (t:ℝ)^195 := by
  have tp : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  rw [Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ pos hi 2) (by positivity)) (by positivity)) ?_
  rw [inv_pow,← pow_mul,← mul_assoc,← pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    ← pow_add]
  exact pow_le_pow_right₀ tp (by omega)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! An explicit power bound for each local factor in the divisor count. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Charging every common divisor to the multiples of that divisor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A product estimate for the sum of inverse square roots of divisors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

open ArithmeticFunction
open scoped zeta

private def invRoot : ArithmeticFunction ℝ where
  toFun d := (√(d:ℝ))⁻¹
  map_zero' := by simp

private theorem invRoot_mul (p q : ℕ) : invRoot (p*q) = invRoot p * invRoot q := by
  change (√((↑(p*q:ℕ)):ℝ))⁻¹ = (√(p:ℝ))⁻¹ * (√(q:ℝ))⁻¹
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity),mul_inv]

private theorem invRoot_one : invRoot 1 = 1 := by
  change (√(↑(1:ℕ):ℝ))⁻¹ = 1
  simp

private theorem invRoot_pow (p j : ℕ) : invRoot (p^j) = ((√(p:ℝ))⁻¹)^j := by
  induction j with
  | zero => rw [pow_zero,pow_zero,invRoot_one]
  | succ j h => rw [pow_succ,pow_succ,invRoot_mul,h]; rfl

def rootFactor (p : ℕ) : ℝ := (1 - (√(p:ℝ))⁻¹)⁻¹

theorem root_gap {p : ℕ} (h : 2 ≤ p) : 0 < 1 - (√(p:ℝ))⁻¹ := by
  have z : 1 < √(p:ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    simpa using (show (1:ℝ) < p by exact_mod_cast (by omega : 1 < p))
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ z)

theorem rootFactor_pos {p : ℕ} (h : 2 ≤ p) : 0 < rootFactor p :=
  inv_pos.mpr (root_gap h)

theorem root_factors {q : ℕ} (hq : 0 < q) :
    ∑ a ∈ q.divisors, (√(a:ℝ))⁻¹ ≤ ∏ p ∈ q.primeFactors, rootFactor p := by
  have f : invRoot.IsMultiplicative := ⟨invRoot_one,fun {p q} _ => invRoot_mul p q⟩
  have g : (↑ζ * invRoot).IsMultiplicative := isMultiplicative_zeta.natCast.mul f
  change ∑ a ∈ q.divisors, invRoot a ≤ _
  rw [← coe_zeta_mul_apply,g.multiplicative_factorization _ hq.ne',Finsupp.prod,
    Nat.support_factorization]
  apply Finset.prod_le_prod₀
  · intro i _
    rw [coe_zeta_mul_apply]
    exact sum_nonneg fun a _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  rw [coe_zeta_mul_apply,Nat.sum_divisors_prime_pow prime]
  simp_rw [invRoot_pow]
  rw [rootFactor,← one_div (1 - (√(p:ℝ))⁻¹),le_div_iff₀ (root_gap prime.two_le),geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A factor estimate and the cost of one interval of primes. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {p m : ℕ} {s : Finset ℕ}

theorem root_factor_le {a : ℝ} (_hp : 2 ≤ p) (g : 1 < a) (le : a^2 ≤ p) :
    rootFactor p ≤ a/(a-1) := by
  have pos : 0 < a := by linarith only [g]
  have u := (Real.le_sqrt pos.le (Nat.cast_nonneg _)).mpr le
  have z := inv_anti₀ pos u
  have id : a/(a-1) = (1-a⁻¹)⁻¹ := by
    rw [show 1-a⁻¹ = (a-1)/a by field_simp]
    field_simp
  rw [id]
  have n : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ g)
  exact inv_anti₀ n (sub_le_sub_left z _)

def bandRatio (m : ℕ) : ℝ := (m:ℝ)/(↑(m-1:ℕ):ℝ)

theorem ratio_small (g : 2 ≤ m) (test : m^m ≤ 4*(m-1)^m) :
    bandRatio m ^ m ≤ 4 := by
  have pos : (0:ℝ) < ↑(m-1:ℕ) := by exact_mod_cast (by omega : 0 < m-1)
  rw [bandRatio,div_pow,div_le_iff₀ (pow_pos pos _)]
  exact_mod_cast test

theorem ratio_one (g : 2 ≤ m) : 1 ≤ bandRatio m := by
  have pos : (0:ℝ) < ↑(m-1:ℕ) := by exact_mod_cast (by omega : 0 < m-1)
  rw [bandRatio,le_div_iff₀ pos,one_mul]
  exact_mod_cast Nat.sub_le m 1

theorem ratio_le (g : 2 ≤ m) (le : m^2 ≤ p) :
    rootFactor p ≤ bandRatio m := by
  have h : 2 ≤ p := (le_trans (by decide : 2 ≤ (2:ℕ)^2) (Nat.pow_le_pow_left g _)).trans le
  unfold bandRatio
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  exact root_factor_le h (by exact_mod_cast (by omega : 1 < m)) (by exact_mod_cast le)

theorem root_bound {c : ℝ} (g : 1 ≤ c)
    (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < m)
    (bound : ∀ p ∈ s, rootFactor p ≤ c) :
    ∏ p ∈ s, rootFactor p ≤ c ^ m := by
  have sub : s ⊆ range m := fun p hp => mem_range.mpr (l p hp)
  have card := card_le_card sub
  rw [card_range] at card
  refine (Finset.prod_le_prod₀ (fun p hp => (rootFactor_pos (h p hp)).le) bound).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ g card

theorem root_band (g : 2 ≤ m) (test : m^m ≤ 4*(m-1)^m)
    (h : ∀ p ∈ s, m^2 ≤ p) (l : ∀ p ∈ s, p < (2*m)^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*m) := by
  have r : ∀ p ∈ s, 2 ≤ p := fun p hp =>
    (le_trans (by decide : 2 ≤ (2:ℕ)^2) (Nat.pow_le_pow_left g _)).trans (h p hp)
  have b := root_bound (ratio_one g) r l (fun p hp => ratio_le g (h p hp))
  refine b.trans ?_
  rw [show (2*m)^2 = m*(4*m) by ring,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (ratio_one g)) _) (ratio_small g test) (4*m)).trans ?_
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← mul_assoc]
  exact le_rfl

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The product over small primes is at most two to the power 2048. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {m : ℕ} {s : Finset ℕ}

theorem initial_band (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 4^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*4) := by
  have each (p) (hp : p ∈ s) : rootFactor p ≤ 4 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast h p hp
    exact (root_factor_le (a := 4/3) (h p hp) (by norm_num)
      (by linarith only [this])).trans (by norm_num)
  refine (root_bound (by norm_num : (1:ℝ) ≤ 4) h l each).trans ?_
  norm_num

theorem next_band (g : 2 ≤ m) (test : m^m ≤ 4*(m-1)^m)
    (prev : ∀ r : Finset ℕ, (∀ p ∈ r, 2 ≤ p) → (∀ p ∈ r, p < m^2) →
      ∏ p ∈ r, rootFactor p ≤ (2:ℝ) ^ (8*m))
    (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < (2*m)^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*(2*m)) := by
  let a := s.filter (· < m^2)
  let b := s.filter (fun p => ¬ p < m^2)
  have u := prev a (fun p hp => h p (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2)
  have z := root_band (s := b) g test
    (fun _ hp => le_of_not_gt (mem_filter.mp hp).2)
    (fun p hp => l p (mem_filter.mp hp).1)
  rw [← prod_filter_mul_prod_filter_not s (· < m^2), show 8*(2*m) = 8*m+8*m by omega,
    pow_add]
  exact mul_le_mul u z
    (prod_nonneg (fun p hp => (rootFactor_pos (h p (mem_filter.mp hp).1)).le)) (by positivity)

theorem below_8 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 8^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*8) :=
  next_band (m := 4) (by decide) (by decide)
    (fun _ => initial_band) h l

theorem below_16 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 16^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*16) :=
  next_band (m := 8) (by decide) (by decide)
    (fun _ => below_8) h l

theorem below_32 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 32^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*32) :=
  next_band (m := 16) (by decide) (by decide)
    (fun _ => below_16) h l

theorem below_64 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 64^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*64) :=
  next_band (m := 32) (by decide) (by decide)
    (fun _ => below_32) h l

theorem below_128 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 128^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*128) :=
  next_band (m := 64) (by decide) (by decide)
    (fun _ => below_64) h l

theorem below_256 (h : ∀ p ∈ s, 2 ≤ p) (l : ∀ p ∈ s, p < 256^2) :
    ∏ p ∈ s, rootFactor p ≤ (2:ℝ) ^ (8*256) :=
  next_band (m := 128) (by decide) (by decide)
    (fun _ => below_128) h l

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bound the large prime factors and express the total loss in the working scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 1500000 in
theorem large_factor {p : ℕ} (hp : 256^2 ≤ p) :
    rootFactor p ^ 2700 ≤ p := by
  have h := ratio_le (m := 256) (by decide) hp
  have l : 2 ≤ p := le_trans (by decide) hp
  refine (pow_le_pow_left₀ (rootFactor_pos l).le h 2700).trans ?_
  have pos : (0:ℝ) < ↑(256-1:ℕ) := by exact_mod_cast (by decide : 0 < 256-1)
  rw [bandRatio,div_pow,div_le_iff₀ (pow_pos pos _)]
  have u : (256:ℕ)^2700 ≤ 256^2*(256-1)^2700 := by decide
  exact_mod_cast u.trans (Nat.mul_le_mul_right _ hp)

set_option exponentiation.threshold 1500000

theorem large_product {q t : ℕ} (big : 6000001 ≤ t) (qp : 0 < q)
    (bound : q ≤ t^26124) (s : Finset ℕ) (sub : s ⊆ q.primeFactors)
    (h : ∀ p ∈ s, 256^2 ≤ p) : ∏ p ∈ s, rootFactor p ≤ (t:ℝ)^84 := by
  apply le_of_pow_le_pow_left₀ (by decide : (2700:ℕ) ≠ 0) (by positivity)
  rw [← prod_pow,← pow_mul]
  have pos (p) (hp : p ∈ s) := rootFactor_pos (Nat.prime_of_mem_primeFactors (sub hp)).two_le
  refine (Finset.prod_le_prod₀ (fun p hp => pow_nonneg (pos p hp).le 2700)
    (fun p hp => large_factor (h p hp))).trans ?_
  have d : ∏ p ∈ s, p ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd q)
  rw [← Nat.cast_prod]
  exact_mod_cast (Nat.le_of_dvd qp d).trans (bound.trans
    (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 26124 ≤ 84*2700)))

theorem root_price {q t : ℕ} (big : 6000001 ≤ t) (qp : 0 < q)
    (bound : q ≤ t^26124) :
    ∑ a ∈ q.divisors, (√(a:ℝ))⁻¹ ≤ (t:ℝ)^192 := by
  let s := q.primeFactors
  have a := below_256 (s := s.filter (· < 256^2))
    (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)
    (fun _ hp => (mem_filter.mp hp).2)
  have b := large_product big qp bound (s.filter (fun p => ¬ p < 256^2))
    (filter_subset _ _) (fun _ hp => le_of_not_gt (mem_filter.mp hp).2)
  have h : (2:ℝ)^(8*256) ≤ (t:ℝ)^108 := by
    have step : (2:ℕ)^(8*256) ≤ t^108 := by
      refine (Nat.pow_le_pow_right (by decide) (by decide : 8*256 ≤ 19*108)).trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (le_trans (by decide : 2^19 ≤ 6000001) big) _
    exact_mod_cast step
  refine (root_factors qp).trans ?_
  rw [← prod_filter_mul_prod_filter_not q.primeFactors (· < 256^2),
    show 192 = 108+84 from rfl,pow_add]
  exact mul_le_mul (a.trans h) b (prod_nonneg (fun p hp =>
    (rootFactor_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le).le)) (by positivity)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Sum the square root of the order loss over successive powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 1500000

variable {M q t r L : ℕ} {a b : ℝ}

theorem root_multiples {p : ℕ} (h : 0 < p) (L : ℕ) :
    ∑ j ∈ range L, (if p ∣ j+1 then √(p:ℝ) else 0) ≤ (√(p:ℝ))⁻¹*(L:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
  have g : (0:ℝ) < p := by exact_mod_cast h
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity),mul_assoc,← sq,Real.sq_sqrt g.le]
  exact_mod_cast Nat.div_mul_le_self L p

theorem root_gcd (big : 6000001 ≤ t) (qp : 0 < q) (bound : q ≤ t^26124) (L : ℕ) :
    ∑ j ∈ range L, √(q.gcd (j+1):ℝ) ≤ (t:ℝ)^192*L := by
  calc
    _ ≤ ∑ j ∈ range L, ∑ r ∈ q.divisors, if r ∣ j+1 then √(r:ℝ) else 0 := by
      refine sum_le_sum (fun j _ => ?_)
      have d := Nat.gcd_dvd_right q (j+1)
      have a : q.gcd (j+1) ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,qp.ne'⟩
      refine le_trans ?_ (single_le_sum (f := fun r => if r ∣ j+1 then √(r:ℝ) else 0)
        (fun r _ => by split <;> positivity) a)
      rw [ite_eq_left d]
    _ ≤ ∑ r ∈ q.divisors, (√(r:ℝ))⁻¹*(L:ℝ) := by
      rw [sum_comm]
      exact sum_le_sum fun p h => root_multiples (Nat.pos_of_mem_divisors h) L
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (root_price big qp bound) (Nat.cast_nonneg _)

theorem root_charge {j s : ℕ} (qp : 0 < q) (rq : r ≤ q) (rm : r ≤ M)
    (sp : 0 < s) (h : q ∣ (j+1)*s ∨ s = M) (tp : 1 ≤ (t:ℝ))
    (ap : 0 ≤ a) (step : (s:ℝ)*b^2 ≤ t*(r*a^2)) :
    b ≤ √(q.gcd (j+1):ℝ)*((t:ℝ)*a) := by
  have d := Nat.gcd_pos_of_pos_left (j+1) qp
  have le : r ≤ q.gcd (j+1)*s := by
    rcases h with y|y
    · exact rq.trans (gcd_charge qp sp y)
    · rw [y]; exact rm.trans (Nat.le_mul_of_pos_left _ d)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast sp : (0:ℝ) < s)
  refine step.trans ?_
  have e : (r:ℝ) ≤ q.gcd (j+1)*(s:ℝ) := by exact_mod_cast le
  have f := mul_le_mul (show (t:ℝ) ≤ (t:ℝ)^2 by nlinarith only [tp])
    (mul_le_mul_of_nonneg_right e (sq_nonneg a)) (by positivity) (by positivity)
  exact f.trans (le_of_eq (by ring))

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The average gcd loss remains small when the order exceeds the cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 1200000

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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! Bounding the second moment of the powers at a stable weighted trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 1500000

theorem weighted_divisor_limit {t q r : ℕ} (base : divisorBase ≤ t)
    (hq : 0 < q) (le : r ≤ q) (cap : r ≤ t^12962) :
    r*q.divisors.card ≤ t^311*q := by
  have big := divisorBase_start.trans base
  have scale : 2^primeCutoff ≤ t :=
    (Nat.le_add_left _ 6000001).trans (divisorBase_eq.ge.trans base)
  have c : (2:ℕ)^(3240*primeCutoff) ≤ t^98998 := by
    rw [mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left scale 3240).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply le_of_pow_le_pow_left₀ (by decide : (360:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ (r*q^359)*(2^(3240*primeCutoff)*q) := Nat.mul_le_mul (by
      rw [pow_succ' r 359]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) (divisor_degree hq.ne')
    _ ≤ (t^12962*q^359)*(t^98998*q) := Nat.mul_le_mul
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

set_option exponentiation.threshold 1500000

theorem weighted_total {L : ℕ} {W : ℕ → ℝ} {S : ℕ → ℕ} (big : 6000001 ≤ t) (scale : divisorBase ≤ t)
    (qp : 0 < q) (rq : r ≤ q) (rm : r ≤ M) (cap : r ≤ t^12962)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A least positive order with a cutoff, for a local predicate closed under subtraction. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! A stable order-weighted trace controls the mean square on every shorter interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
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

theorem stable_powers (big : 6000001 ≤ t) (scale : divisorBase ≤ t) (mp : 0 < M) (ms : M ≤ t^12962)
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
end BGT.Gap.Power.Rotations.Interval.Pilot
end

/-! The fourth-power score implies a square-root loss on the average. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Interval.Pilot
open BGT.Gap.Power.Rotations.Pilot
open BGT.Gap.Power.Rotations.Sketch
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {t M : ℕ} {A : ℕ → Prop} {W : ℕ → ℝ}

theorem bounded_orders (mp : 0 < M)
    (step : ∀ i ≤ M*M, ∀ j < i, A i → A j → A (i-j)) :
    ∃ q, 0 < q ∧ q ≤ M*M ∧ clipped A M ≤ q ∧
      ∀ j < M, q ∣ (j+1)*clipped (fun i => A ((j+1)*i)) M ∨
        clipped (fun i => A ((j+1)*i)) M = M := by
  have a := Nat.mul_pos mp mp
  refine ⟨clipped A (M*M),clipped_pos A a,clipped_le _ _,?_,?_⟩
  · rcases (clipped_mem (M := M*M) (A := A)) with h|h
    · rw [h]
      exact (clipped_le A M).trans (Nat.le_mul_of_pos_right _ mp)
    exact clipped_min h.1.1 h.2
  intro j hj
  rcases (clipped_mem (M := M) (A := fun i => A ((j+1)*i))) with h|h
  · exact Or.inr h
  exact Or.inl (clipped_dvd a step (by exact Nat.mul_pos (Nat.succ_pos _) h.1.1)
    (Nat.mul_le_mul hj h.1.2) h.2)

set_option exponentiation.threshold 1500000

theorem root_average (big : 6000001 ≤ t) (mp : 0 < M) (ms : M ≤ t^13062)
    {k L : ℕ} (le : L ≤ M)
    (step : ∀ i ≤ M*M, ∀ j < i, A (k*i) → A (k*j) → A (k*(i-j)))
    (wp : 0 ≤ W k)
    (gain : ∀ j < M, quality A W M (k*(j+1)) ≤ (t:ℝ)*quality A W M k) :
    ∑ j ∈ range L, W (k*(j+1)) ≤ (L:ℝ)*((t:ℝ)^193*W k) := by
  obtain ⟨q,qp,lim,rq,div⟩ := bounded_orders (A := fun i => A (k*i)) mp step
  have bound : q ≤ t^26124 := by
    rw [show 26124 = 13062+13062 from rfl,pow_add]
    exact lim.trans (Nat.mul_le_mul ms ms)
  have tp : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  calc
    _ ≤ ∑ j ∈ range L, √(q.gcd (j+1):ℝ)*((t:ℝ)*W k) := by
      refine sum_le_sum fun j hj => ?_
      have l := (mem_range.mp hj).trans_le le
      exact root_charge qp rq (local_bound A M k) (clipped_pos _ mp)
        (by simpa only [localOrder,mul_assoc] using div j l) tp wp (gain j l)
    _ ≤ (t:ℝ)^192*L*((t:ℝ)*W k) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (root_gcd big qp bound L) (by positivity)
    _ = _ := by rw [show 193 = 192+1 from rfl,pow_succ _ 192]; ring

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations.Interval.Pilot
end
