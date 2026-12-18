/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RawAction

/-! After partial transposition each marginal has operator norm at most the norm of the first covariance. The estimate is independent of the other slots. -/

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

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem rows_energy (e : X ≃ U × V) (f : Rows X E) :
    ‖f‖^2 = ∑ y, ∑ a, ‖f (e.symm (a,y))‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]

theorem sum_first (e : X ≃ U × V) {v : X → E} (ub : ‖mat (raw v)‖ ≤ δ)
    (f : Rows X E) :
    (∑ y, ∑ a, ∑ b, ∑ z, ⟪v (e.symm (b,z)),f (e.symm (a,y))⟫^2) ≤ δ*‖f‖^2 := by
  rw [rows_energy e,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := raw_bound v (f (e.symm (a,y))) ub
  rwa [← e.symm.sum_comp (fun x => ⟪v x,f (e.symm (a,y))⟫^2),Fintype.sum_prod_type] at h

theorem flipped_norm (h : Cooperates s e) (v : (I → D) → E) :
    ‖flippedBlock v s‖ ≤ ‖mat (raw v)‖ := by
  refine bilinear_cap _ (norm_nonneg _) fun f g => ?_
  rw [PiLp.inner_apply,← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [flipped_row h,sum_inner,real_inner_smul_left]
  have b := sum_first e (v := v) le_rfl f
  conv_lhs at b => arg 2; ext y; rw [sum_comm]
  rw [mul_add]
  refine le_trans ?_ (add_le_add b (sum_first e (v := v) le_rfl g))
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun y _ => sum_le_sum fun a _ => sum_le_sum fun m _ =>
    sum_le_sum fun z _ => by
      nlinarith only [sq_nonneg (⟪v (e.symm (a,z)),f (e.symm (m,y))⟫-
        ⟪v (e.symm (m,z)),g (e.symm (a,y))⟫)]

end Sketch
end BGT.Gap.Power.Rotations
