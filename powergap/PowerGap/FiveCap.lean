/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiveSlots

/-! The dimension factor from partial transpose is paid once for the five disjoint blocks. -/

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

theorem five_cap {p q : Finset I} (b : OrthonormalBasis D ℝ E) (v : (I → D) → E)
    (a : Disjoint s t) (d : Disjoint s r) (c : Disjoint t r)
    (h : Disjoint s p) (y : Disjoint t p) (z : Disjoint r p)
    (i : Disjoint s q) (j : Disjoint t q) (k : Disjoint r q) (l : Disjoint p q) :
    ‖block v s * (block v t * (block v r * (block v p * block v q)))‖ ≤
      (finrank ℝ E : ℝ)*‖mat (raw v)‖^5 := by
  refine ((reverse_five v a d c h y z i j k l).bound b).trans ?_
  rw [finrank_eq_card_basis b.toBasis]
  have link (u : Finset I) {T : Rows (I → D) E →L[ℝ] Rows (I → D) E} {k : ℕ}
      (h : ‖T‖ ≤ ‖mat (raw v)‖^k) :
      ‖flippedBlock v u * T‖ ≤ ‖mat (raw v)‖^(k+1) := by
    rw [pow_succ']
    exact (norm_mul_le _ T).trans
      (mul_le_mul (flipped_cap v u) h (norm_nonneg T) (norm_nonneg _))
  have first : ‖flippedBlock v s‖ ≤ ‖mat (raw v)‖^1 := by
    rw [pow_one]
    exact flipped_cap _ _
  exact mul_le_mul_of_nonneg_left (link q (link p (link r (link t first)))) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
