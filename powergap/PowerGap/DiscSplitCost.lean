/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscSlopes

/-! Odd rows and doubling operations each cost one quadratic budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

variable {z₀ : ℕ → ℂ}


omit [FiniteDimensional ℝ E] in
theorem SweepBound.next (a : SweepBound N m z₀ (powerCoeff T x y) ε) (p : 0 ≤ ε) (c : (N:ℝ) ≤ η)
    (q : ‖T‖ ≤ 1) (r : ‖x‖ ≤ 1) (s : ‖y‖ ≤ 1)
    (w : ∀ k ∈ range N, OnRadius (phase N k) (z₀ k)) :
    SweepBound N (m+1) z₀ (powerCoeff T x y) (ε+η) := by
  have b (k : ℕ) (hk : k ∈ range N) := radial_norm ((Nat.zero_le _).trans_lt (mem_range.mp hk)) (w k hk)
  have d : ε*m + N*((m:ℝ)+1) ≤ (ε+η)*((m:ℝ)+1) := by
    linarith only [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (m:ℝ)+1),p]
  constructor
  · simp only [down_succ,Nat.cast_succ]
    refine (step_bound a.1 ?_).trans d
    intro k hk
    exact (coeff_poly q r s (b k hk) m).trans (le_add_of_nonneg_right zero_le_one)
  simp only [up_succ,Nat.cast_succ]
  refine (step_bound a.2 ?_).trans d
  intro k hk
  rw [norm_mul,show ‖(m+1:ℂ)‖ = (m:ℝ)+1 by
    norm_cast]
  exact mul_le_of_le_one_right (by positivity) (coeff_unit q r s (b k hk) m)

theorem double_cost {f g c : ℕ → ℂ}
    (a : ∑ k ∈ range N, ‖f k‖ ≤ ε*m) (b : ∑ k ∈ range N, ‖g k‖ ≤ η*m)
    (p : 0 ≤ η) (s : ∀ k ∈ range N, ‖c k‖ ≤ 1) :
    ∑ k ∈ range N, ‖2 * (c k * f k) + g k‖ ≤ (ε+η)*((m+m:ℕ):ℝ) := by
  have t (k : ℕ) (hk : k ∈ range N) :
      ‖2 * (c k * f k) + g k‖ ≤ 2 * ‖f k‖ + ‖g k‖ := by
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (s k hk)) (by norm_num)
  refine (sum_le_sum t).trans ?_
  rw [sum_add_distrib,← mul_sum,Nat.cast_add]
  linarith only [a,b,mul_nonneg p (Nat.cast_nonneg (α := ℝ) m)]
end Disc

end Sketch
end BGT.Gap.Power.Rotations
