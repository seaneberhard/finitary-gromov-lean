/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnRenew
public import PowerGap.DiscReturnDisc

/-! Truncating the first-return identity costs only the final geometric tail. -/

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

variable {V : Rot E}


variable [Nontrivial E]

theorem traceAt_series (V : Rot E) (N : ℕ) (z : ℂ) :
    (∑ i ∈ range N, (traceAt V i:ℂ)*z^i) + (traceAt V N:ℂ)*z^N = 1 + signal N V z := by
  rw [← sum_range_succ,sum_range_succ',add_comm]
  have a : traceAt V 0 = 1 := by rw [traceAt,pow_zero,map_one,tau_one]
  rw [a,Complex.ofReal_one,pow_zero,mul_one,signal,realPoly,poly,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  unfold traceAt coeff
  ring

theorem jump_short (V : Rot E) (N : ℕ) (u : ‖z‖ ≤ 1) :
    ‖jump N V z * (∑ j ∈ range N, (traceAt V j:ℂ)*z^j) - signal N V z‖ ≤
      (N:ℝ)^2*‖z‖^N := by
  rw [jump,sum_mul,← renew_low]
  simp only [Finset.mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum (g := fun _ => ‖z‖^N) ?_)).trans ?_)
  · intro j _
    split
    · rw [Complex.ofReal_mul,show i+j+1=i+1+j by omega,pow_add z (i+1) j]
      rw [show (visit V i:ℂ)*z^(i+1)*((traceAt V j:ℂ)*z^j) -
        (visit V i:ℂ)*traceAt V j * (z^(i+1)*z^j) = 0 by ring,norm_zero]
      positivity
    rw [sub_zero,mul_mul_mul_comm,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,← pow_add,norm_pow]
    exact (mul_le_of_le_one_left (by positivity)
      ((mul_le_of_le_one_right (abs_nonneg _) (traceAt_bound V j)).trans (visit_bound V i))).trans
        (pow_le_pow_of_le_one (norm_nonneg _) u (by omega))
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact (by ring : _ = (N:ℝ)^2*‖z‖^N).le

theorem jump_near (V : Rot E) (pos : 0 < N) (u : ‖z‖ ≤ 1)
    (t : 3*‖z‖^N + ‖z‖^2 ≤ 1) :
    ‖jump N V z * (1 + signal N V z) - signal N V z‖ ≤
      ((N:ℝ)^2+1)*‖z‖^N := by
  have b := jump_short V N u
  rw [← traceAt_series,mul_add,add_sub_right_comm,add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add b ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (jump_unit V pos t)).trans
    (mul_le_of_le_one_left (by positivity) (traceAt_bound V _))
end Disc

end Sketch
end BGT.Gap.Power.Rotations
