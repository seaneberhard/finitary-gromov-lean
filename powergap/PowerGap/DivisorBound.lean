/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DivisorFactors

/-! The average gcd loss remains small when the order exceeds the cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
end BGT.Gap.Power.Rotations
