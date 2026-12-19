/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Cap
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! A smaller average gcd loss at an explicit larger starting parameter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 1200000

theorem cutoff_exists : ∃ x : ℕ, x = 2^360 := ⟨_,rfl⟩
def primeCutoff : ℕ := Classical.choose cutoff_exists
theorem primeCutoff_eq : primeCutoff = 2^360 := Classical.choose_spec cutoff_exists

/-- Keep the very large but explicit threshold out of kernel reduction. -/
theorem base_exists : ∃ x : ℕ, x = 600001 + 2^primeCutoff := ⟨_,rfl⟩

def divisorBase : ℕ := Classical.choose base_exists

theorem divisorBase_eq : divisorBase = 600001 + 2^primeCutoff :=
  Classical.choose_spec base_exists

theorem divisorBase_start : 600001 ≤ divisorBase :=
  divisorBase_eq.symm ▸ Nat.le_add_right _ _

namespace Spectrum

theorem dividend_factor {p : ℕ} (prime : 2 ≤ p) (a : ℕ) :
    (a+1)^360 ≤ (if p < primeCutoff then 2^3240 else 1) * p^a := by
  split
  · let r := a/360
    have low : a+1 ≤ 2^9*2^r := by
      have u : a+1 ≤ 360 * (r+1) := by unfold r; omega
      exact u.trans (Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self (n := r)))
    refine (Nat.pow_le_pow_left low 360).trans ?_
    rw [mul_pow,← pow_mul,← pow_mul]
    refine Nat.mul_le_mul (by rfl) ?_
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self a 360)).trans
      (Nat.pow_le_pow_left prime a)
  · rename_i big
    rw [one_mul]
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a) : a+1 ≤ 2^a) 360).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (primeCutoff_eq.ge.trans (le_of_not_gt big)) _

private theorem count_minor_primes (S : Finset ℕ) (m a : ℕ) :
    (∏ p ∈ S, if p < m then 2^a else (1:ℕ)) ≤ 2^(a*m) := by
  have h : S.filter (· < m) ⊆ range m := by
    intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  rw [← prod_filter,prod_const,← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (by simpa using card_le_card h))

theorem divisor_degree {q : ℕ} (hq : q ≠ 0) :
    q.divisors.card^360 ≤ 2^(3240*primeCutoff)*q := by
  rw [Nat.card_divisors hq,← prod_pow]
  refine (prod_le_prod (f := fun p => (q.factorization p+1)^360) (s := q.primeFactors)
      (fun p hp => dividend_factor (Nat.prime_of_mem_primeFactors hp).two_le _)).trans ?_
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hq]
  exact Nat.mul_le_mul_right _ (count_minor_primes q.primeFactors primeCutoff 3240)

theorem divisor_limit {t q r : ℕ} (base : divisorBase ≤ t)
    (hq : 0 < q) (le : r ≤ q) (cap : r ≤ t^65000) :
    r*q.divisors.card ≤ t^191*q := by
  have big := divisorBase_start.trans base
  have scale : 2^primeCutoff ≤ t :=
    (Nat.le_add_left _ 600001).trans (divisorBase_eq.ge.trans base)
  have c : (2:ℕ)^(3240*primeCutoff) ≤ t^3760 := by
    rw [mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left scale 3240).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply le_of_pow_le_pow_left₀ (by decide : (360:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ (r*q^359)*(2^(3240*primeCutoff)*q) := Nat.mul_le_mul (by
      rw [pow_succ' r 359]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)) (divisor_degree hq.ne')
    _ ≤ (t^65000*q^359)*(t^3760*q) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_right _ c)
    _ = _ := by rw [mul_mul_mul_comm,← pow_add,← pow_succ,← pow_mul]

end Spectrum

end Sketch
end BGT.Gap.Power.Rotations
