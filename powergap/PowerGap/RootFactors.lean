/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GcdCost
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! A product estimate for the sum of inverse square roots of divisors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
end BGT.Gap.Power.Rotations
