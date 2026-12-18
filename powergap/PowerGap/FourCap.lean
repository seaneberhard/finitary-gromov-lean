/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FourSlots

/-! Four disjoint inputs cost only one loss from the dimension of the output. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {I D X U V E F : Type} [Fintype I] [DecidableEq I] [Fintype D]
  [Fintype X] [Fintype U] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {θ δ : ℝ}

variable {s t r : Finset I} {v : (I → D) → E} {e : (I → D) ≃ U × V}

theorem four_cap {p : Finset I} (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (a : Disjoint s t) (d : Disjoint s r) (c : Disjoint t r)
    (h : Disjoint s p) (y : Disjoint t p) (z : Disjoint r p) :
    ‖block v s * (block v t * (block v r * block v p))‖ ≤
      (finrank ℝ E : ℝ)*‖mat (raw v)‖^4 := by
  refine ((reverse_four v a d c h y z).bound b).trans ?_
  rw [finrank_eq_card_basis b.toBasis,pow_succ',pow_succ' _ 2,sq]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le (flippedBlock v p) (flippedBlock v r * (flippedBlock v t * flippedBlock v s))).trans
    (mul_le_mul (flipped_cap v p) ?_ (norm_nonneg (flippedBlock v r * (flippedBlock v t * flippedBlock v s))) (norm_nonneg (mat (raw v))))) (by positivity)
  refine (norm_mul_le (flippedBlock v r) (flippedBlock v t * flippedBlock v s)).trans (mul_le_mul (flipped_cap v r) ?_ (norm_nonneg (flippedBlock v t * flippedBlock v s)) (norm_nonneg (mat (raw v))))
  exact (norm_mul_le (flippedBlock v t) (flippedBlock v s)).trans
    (mul_le_mul (flipped_cap v t) (flipped_cap v s) (norm_nonneg (flippedBlock v s)) (norm_nonneg (mat (raw v))))

end Sketch
end BGT.Gap.Power.Rotations
