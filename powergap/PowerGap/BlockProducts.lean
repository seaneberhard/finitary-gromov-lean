/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BlockPurity
public import PowerGap.TwoSlots
public import PowerGap.ThreeSlots
public import PowerGap.FlippedNorm

/-! Bound products over disjoint slot sets by paying the dimension once. -/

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

omit [FiniteDimensional ℝ E] in
theorem bounded_test (A : E →L[ℝ] E) (x : E) (h : ‖x‖ ≤ 1) :
    ⟪x,A x⟫ ≤ ‖A‖ := by
  exact (real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans
    ((A.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) h)))

theorem flipped_cap (v : (I → D) → E) (s : Finset I) :
    ‖flippedBlock v s‖ ≤ ‖mat (raw v)‖ := flipped_norm (split_cooperates s) v

theorem pair_cap (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (a : Disjoint s t) (x : Rows (I → D) E) (n : ‖x‖ = 1) :
    ⟪block v s x,block v t x⟫ ≤ (finrank ℝ E : ℝ)*‖mat (raw v)‖^2 := by
  have u := block_symm (split_cooperates s) (EuclideanSpace.basisFun _ ℝ) v x (block v t x)
  refine (le_of_eq u).trans ((bounded_test (block v s * block v t) x n.le).trans
    (((reverse_pair v a).bound b).trans ?_))
  rw [finrank_eq_card_basis b.toBasis,sq]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le (flippedBlock v t) (flippedBlock v s)).trans
    (mul_le_mul (flipped_cap v t) (flipped_cap v s)
      (norm_nonneg (flippedBlock v s)) (norm_nonneg (mat (raw v))))) (by positivity)

theorem triple_cap (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (a : Disjoint s t) (d : Disjoint s r) (c : Disjoint t r)
    (x : Rows (I → D) E) (n : ‖x‖ = 1) :
    ⟪block v s x,block v t (block v r x)⟫ ≤ (finrank ℝ E : ℝ)*‖mat (raw v)‖^3 := by
  have u := block_symm (split_cooperates s) (EuclideanSpace.basisFun _ ℝ) v x (block v t (block v r x))
  refine (le_of_eq u).trans ((bounded_test (block v s * (block v t * block v r)) x n.le).trans
    (((reverse_triple v a d c).bound b).trans ?_))
  rw [finrank_eq_card_basis b.toBasis,pow_succ',sq]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le (flippedBlock v r) (flippedBlock v t * flippedBlock v s)).trans
    (mul_le_mul (flipped_cap v r) ?_
      (norm_nonneg (flippedBlock v t * flippedBlock v s)) (norm_nonneg (mat (raw v))))) (by positivity)
  exact (norm_mul_le (flippedBlock v t) (flippedBlock v s)).trans
    (mul_le_mul (flipped_cap v t) (flipped_cap v s)
      (norm_nonneg (flippedBlock v s)) (norm_nonneg (mat (raw v))))

end Sketch
end BGT.Gap.Power.Rotations
