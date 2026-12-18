/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EndWeight

/-! Use the common covariance for the two end factors of a product after partial transpose. -/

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

variable {A B : Rows (I → D) E →L[ℝ] Rows (I → D) E}

theorem flipped_sandwich (v : (I → D) → E) (s t : Finset I) (B : Rows (I → D) E →L[ℝ] Rows (I → D) E)
    (f g : Rows (I → D) E) :
    2*⟪(flippedBlock v t * (B * flippedBlock v s)) f,g⟫ ≤
      (‖B‖ * ‖mat (raw v)‖)*(marginalInputWeight v f + marginalInputWeight v g) := by
  rw [mul_apply_eq_comp,mul_apply_eq_comp,flipped_symmetric (split_cooperates t)]
  have h (x y : Rows (I → D) E) : 2*⟪B x,y⟫ ≤ ‖B‖*(‖x‖^2+‖y‖^2) := by
    have z := (real_inner_le_norm _ y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))
    linarith only [z,mul_nonneg (norm_nonneg B) (sq_nonneg (‖x‖-‖y‖))]
  refine (h _ _).trans ?_
  rw [mul_assoc,mul_add ‖mat (raw v)‖]
  exact mul_le_mul_of_nonneg_left (add_le_add (flipped_weight s v f)
    (flipped_weight t v g)) (norm_nonneg B)

theorem Reverses.weighted (norm : ∑ x, ‖v x‖^2 ≤ 1)
    (h : Reverses A (flippedBlock v t * (B * flippedBlock v s))) :
    ‖A‖ ≤ ‖B‖ * ‖mat (raw v)‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine bilinear_cap _ (by positivity) fun f g => ?_
  conv_lhs => rw [← place_expand b f,← place_expand b g]
  simp only [map_sum,sum_inner,inner_sum,h _ _ _ _,mul_sum]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    flipped_sandwich v s t B _ _).trans ?_
  simp only [← mul_sum,sum_add_distrib]
  conv_lhs =>
    arg 2
    arg 1
    rw [sum_comm]
  rw [end_weight,end_weight]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_right (sq_nonneg _) norm) (mul_le_of_le_one_right (sq_nonneg _) norm))
    (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
