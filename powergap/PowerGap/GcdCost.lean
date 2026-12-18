/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DivisorFactors

/-! Charging every common divisor to the multiples of that divisor. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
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
end BGT.Gap.Power.Rotations
