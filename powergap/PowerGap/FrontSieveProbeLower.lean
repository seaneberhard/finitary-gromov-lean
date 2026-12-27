/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveProbeTrace

/-! Repeated Cauchy–Schwarz raises a large quadratic form to a large trace moment. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

namespace Sample

variable {A B R : Type} {n k J h : ℕ}

open Matrix
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {X Y : Matrix I I ℝ} {u : I → ℝ}

omit [DecidableEq I] in
theorem cs (u v : I → ℝ) :
    (u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u)*(v ⬝ᵥ v) := by
  simpa only [dotProduct,pow_two] using sum_mul_sq_le_sq_mul_sq univ u v

omit [DecidableEq I] in
theorem projection (X : Matrix I I ℝ) (u : I → ℝ) :
    (X *ᵥ u) ⬝ᵥ (X *ᵥ u) ≤ (X*Xᵀ).trace * (u ⬝ᵥ u) := by
  change (∑ i, (X i ⬝ᵥ u) * (X i ⬝ᵥ u)) ≤ (∑ i, (X*Xᵀ) i i) * _
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => by rw [← pow_two]; exact cs (X i) u

theorem symmetric_square (x : Xᵀ = X) (u : I → ℝ) :
    u ⬝ᵥ (X^2 *ᵥ u) = (X *ᵥ u) ⬝ᵥ (X *ᵥ u) := by
  rw [pow_two,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,x]

theorem squared {z : ℝ} (hz : 0 ≤ z) (x : Xᵀ = X)
    (p : 0 < u ⬝ᵥ u) (h : z * (u ⬝ᵥ u) < u ⬝ᵥ (X *ᵥ u)) :
    z^2 * (u ⬝ᵥ u) < u ⬝ᵥ (X^2 *ᵥ u) := by
  rw [symmetric_square x]
  have y := (pow_lt_pow_left₀ h (mul_nonneg hz p.le) (by decide : (2:ℕ) ≠ 0)).trans_le
    (cs u (X *ᵥ u))
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [y]

theorem large_power {z : ℝ} (hz : 0 ≤ z) (x : Xᵀ = X)
    (p : 0 < u ⬝ᵥ u) (h : z * (u ⬝ᵥ u) < u ⬝ᵥ (X *ᵥ u)) (k : ℕ) :
    z^(2^k) * (u ⬝ᵥ u) < u ⬝ᵥ (X^(2^k) *ᵥ u) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,pow_mul,pow_mul X]
    exact squared (pow_nonneg hz _) (by rw [transpose_pow,x]) p ih

theorem trace_test {z : ℝ} (hz : 0 ≤ z) (x : Xᵀ = X)
    (p : 0 < u ⬝ᵥ u) (dyadic : h = 2^k)
    (b : (X^(2*h)).trace ≤ z^(2*h)) :
    u ⬝ᵥ (X *ᵥ u) ≤ z * (u ⬝ᵥ u) := by
  by_contra! y
  have i := large_power hz x p y k
  rw [← dyadic] at i
  have sym : (X^h)ᵀ = X^h := by rw [transpose_pow,x]
  have a := squared (pow_nonneg hz h) sym p i
  rw [symmetric_square sym] at a
  have d := a.trans_le (projection _ u)
  rw [sym,← pow_two,← pow_mul,← pow_mul,mul_comm h 2] at d
  exact (not_le_of_gt d) (mul_le_mul_of_nonneg_right b p.le)

end Sample
end Growth.Sieve
