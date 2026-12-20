/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscReturnStart
public import PowerGap.DiscTriangle

/-! First-return convolution by telescoping one matrix power at a time. -/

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


def traceAt (V : Rot E) (i : ℕ) := tau (op (V^i))

theorem traceAt_bound (V : Rot E) (n : ℕ) : |traceAt V n| ≤ 1 :=
  (tau_bound _).trans (norm_op _)

variable [Nontrivial E]

theorem renew (V : Rot E) (n : ℕ) :
    ∑ i ∈ range (n+1), visit V i * traceAt V (n-i) = coeff V n := by
  let f (i : ℕ) := tau (op (V^(n+1-i)) * away V i)
  have h (i : ℕ) (hi : i ∈ range (n+1)) :
      visit V i * traceAt V (n-i) = f i - f (i+1) := by
    have := mem_range.mp hi
    unfold f
    rw [show n+1-i=n-i+1 by omega,show n+1-(i+1)=n-i by omega,
      pow_succ,map_mul op,mul_assoc,show away V (i+1) = op V * away V i - visit V i • 1 from rfl,mul_sub,map_sub,sub_sub_cancel,
      mul_smul_comm,mul_one,map_smul,smul_eq_mul,traceAt]
  rw [sum_congr rfl h,sum_range_sub']
  unfold f
  rw [Nat.sub_self,pow_zero,map_one,one_mul,away_trace,sub_zero,Nat.sub_zero,away,mul_one,coeff]

theorem renew_low (V : Rot E) (z : ℂ) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N,
      if i+j<N then (↑(visit V i * traceAt V j):ℂ)*z^(i+j+1) else 0) =
    signal N V z := by
  rw [grid_low (fun i j => (↑(visit V i * traceAt V j):ℂ))]
  unfold signal realPoly poly
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_sum,renew,pow_succ]
  ring
end Disc

end Sketch
end BGT.Gap.Power.Rotations
