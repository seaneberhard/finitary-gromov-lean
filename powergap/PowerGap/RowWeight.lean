/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FiveCap

/-! The energy of a flipped block is bounded by the first covariance weighted against the input. -/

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

def marginalInputWeight (v : X → E) (f : Rows X E) := ∑ x, ∑ z, ⟪v z,f x⟫^2

omit [FiniteDimensional ℝ E] in
theorem expand_weight (e : X ≃ U × V) (v : X → E) (f : Rows X E) :
    marginalInputWeight v f = ∑ y, ∑ a, ∑ b, ∑ z, ⟪v (e.symm (b,z)),f (e.symm (a,y))⟫^2 := by
  rw [marginalInputWeight,← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun a _ => by
    rw [← e.symm.sum_comp,Fintype.sum_prod_type]

theorem flipped_test (h : Cooperates s e) (v : (I → D) → E) (f g : Rows (I → D) E)
    (a : ℝ) :
    2*a*⟪flippedBlock v s f,g⟫ ≤ a^2*marginalInputWeight v f+marginalInputWeight v g := by
  rw [PiLp.inner_apply,← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [flipped_row h,sum_inner,real_inner_smul_left]
  rw [expand_weight e,expand_weight e]
  conv_rhs =>
    arg 1; arg 2; arg 2; ext y; rw [sum_comm]
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun y _ => sum_le_sum fun a' _ => sum_le_sum fun m _ =>
    sum_le_sum fun z _ => by
      nlinarith only [sq_nonneg (a*⟪v (e.symm (a',z)),f (e.symm (m,y))⟫-
        ⟪v (e.symm (m,z)),g (e.symm (a',y))⟫)]

theorem flipped_weight (s : Finset I) (v : (I → D) → E) (f : Rows (I → D) E) :
    ‖flippedBlock v s f‖^2 ≤ ‖mat (raw v)‖*marginalInputWeight v f := by
  have d : 0 ≤ ‖mat (raw v)‖ := norm_nonneg _
  let y := flippedBlock v s f
  have a := flipped_test (split_cooperates s) v f y ‖mat (raw v)‖
  have b := sum_first (splitSet s D) (v := v) le_rfl y
  rw [← expand_weight] at b
  change 2*‖mat (raw v)‖*⟪y,y⟫ ≤ _ at a
  rw [real_inner_self_eq_norm_sq] at a
  rcases d.eq_or_lt with u|u
  · have k := (flipped_cap v s).trans u.ge
    have z := (flippedBlock v s).le_opNorm f
    have w := z.trans (mul_nonpos_of_nonpos_of_nonneg k (norm_nonneg _))
    rw [w.antisymm (norm_nonneg _),← u]
    simp
  exact le_of_mul_le_mul_left (by nlinarith only [a,b]) u

end Sketch
end BGT.Gap.Power.Rotations
