/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RootPrice

/-! Sum the square root of the order loss over successive powers. -/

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

variable {M q t r L : ℕ} {a b : ℝ}

theorem root_multiples {p : ℕ} (h : 0 < p) (L : ℕ) :
    ∑ j ∈ range L, (if p ∣ j+1 then √(p:ℝ) else 0) ≤ (√(p:ℝ))⁻¹*(L:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
  have g : (0:ℝ) < p := by exact_mod_cast h
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity),mul_assoc,← sq,Real.sq_sqrt g.le]
  exact_mod_cast Nat.div_mul_le_self L p

theorem root_gcd (big : 6000001 ≤ t) (qp : 0 < q) (bound : q ≤ t^2200924) (L : ℕ) :
    ∑ j ∈ range L, √(q.gcd (j+1):ℝ) ≤ (t:ℝ)^932*L := by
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
end BGT.Gap.Power.Rotations
