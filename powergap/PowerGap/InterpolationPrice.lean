/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrderInterpolator

/-! The small excess in the coefficient sum costs at most a factor two in the complete product. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

variable {N M m H : ℕ}

def excess (N : ℕ) : ℝ := 1 / (16*N)
def weight (N : ℕ) : ℝ := 1 + excess N

theorem excess_nonneg (N : ℕ) : 0 ≤ excess N := by unfold excess; positivity
theorem weight_one (N : ℕ) : 1 ≤ weight N := le_add_of_nonneg_right (excess_nonneg _)
theorem weight_pos (N : ℕ) : 0 < weight N := lt_of_lt_of_le zero_lt_one (weight_one _)

theorem excess_le (p : 0 < N) : excess N ≤ 1 := by
  have n : (1:ℝ) ≤ N := by exact_mod_cast p
  rw [excess,div_le_iff₀ (by positivity)]
  linarith only [n]

theorem weight_le (p : 0 < N) : weight N ≤ 2 := by
  unfold weight
  linarith only [excess_le p]

theorem weight_power (p : 0 < N) : (weight N)^(8*N) ≤ 2 := by
  have e := one_add_mul_le_pow (show -2 ≤ -excess N by linarith only [excess_le p]) (8*N)
  have v : 1+((8*N:ℕ):ℝ)* -excess N = 1/2 := by
    rw [excess]
    push_cast
    field_simp
    ring
  rw [v] at e
  have b : weight N * (1 + -excess N) ≤ 1 := by
    unfold weight
    nlinarith only [sq_nonneg (excess N)]
  have h := pow_le_one₀ (mul_nonneg (weight_pos N).le (by linarith only [excess_le p]))
    b (n := 8*N)
  rw [mul_pow] at h
  linarith only [(mul_le_mul_of_nonneg_left e (pow_nonneg (weight_pos N).le (8*N))).trans h]

theorem price_fits {K : ℕ} (p : 0 < N) (room : 32*N*K ≤ 2^m) :
    weight N * (K * (1/2:ℝ)^m) ≤ weight N - 1 := by
  have e : 32 * (N:ℝ) * K ≤ 2^m := by exact_mod_cast room
  refine (mul_le_mul_of_nonneg_right (weight_le p) (by positivity : (0:ℝ) ≤ K*(1/2:ℝ)^m)).trans ?_
  rw [weight,add_sub_cancel_left,excess,div_pow,one_pow]
  field_simp
  linarith only [e]

theorem weighted_interpolator (C : Type) [Fintype C] (h : 128 ≤ H) (p : 0 < M)
    (np : 0 < N) (room : 32*N*binCount M (Fintype.card C) ≤ 2^m) :
    Nonempty (Interpolator M m H (weight N) C) :=
  interpolator_exists C h p (weight_pos _) (price_fits np room)

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
