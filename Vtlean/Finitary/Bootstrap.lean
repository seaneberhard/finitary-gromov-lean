import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Quadratic decay of commutator bounds -/

namespace Vtlean.Finitary

/-- The scalar estimate used to iterate commutator contraction. -/
theorem squaring_bound (a : ℕ → ℝ) (ν : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hν : 0 ≤ ν) (hν' : ν ≤ 0.0625)
    (hstep : ∀ n, a (n + 1) ≤ 2 * (a n) ^ 2 + ν) (n : ℕ) :
    a n ≤ 0.25 * (4 * a 0) ^ (2 ^ n) + 2 * ν := by
  induction n with
  | zero =>
      simp only [pow_zero, pow_one]
      linarith
  | succ n ih =>
      have hs := pow_le_pow_left₀ (ha n) ih 2
      have he : (4 * a 0) ^ (2 ^ (n + 1)) = ((4 * a 0) ^ (2 ^ n)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [he]
      have hrest : 0 ≤ ν * (1 - 16 * ν) :=
        mul_nonneg hν (by linarith)
      nlinarith [hstep n, sq_nonneg ((4 * a 0) ^ (2 ^ n) - 8 * ν)]

end Vtlean.Finitary
