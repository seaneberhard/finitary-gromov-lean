/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RowWeight

/-! Sum the endpoint weights in orthonormal coordinates. Only the trace of the common marginal remains. -/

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

theorem flipped_symmetric (h : Cooperates s e) (v : (I → D) → E) (f g : Rows (I → D) E) :
    ⟪flippedBlock v s f,g⟫ = ⟪f,flippedBlock v s g⟫ := by
  rw [real_inner_comm _ f,PiLp.inner_apply,PiLp.inner_apply,← e.symm.sum_comp,
    ← e.symm.sum_comp (fun x => ⟪flippedBlock v s g x,f x⟫),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [flipped_row h,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun m _ => sum_congr rfl fun z _ =>
    mul_comm _ _

omit [FiniteDimensional ℝ E] in
theorem end_weight {K : Type} [Fintype K] (b : OrthonormalBasis K ℝ E)
    (v : X → E) (f : Rows X E) :
    ∑ i, ∑ j, marginalInputWeight v (place (coord b f i) (b j)) =
      ‖f‖^2 * (∑ z, ‖v z‖^2) := by
  have u (r : X → ℝ) :
      ∑ j, marginalInputWeight v (place r (b j)) = (∑ x, (r x)^2)*(∑ z, ‖v z‖^2) := by
    simp only [marginalInputWeight,place_apply,real_inner_smul_right,mul_pow]
    rw [sum_comm,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [← mul_sum, b.sum_sq_inner_left]
  simp only [u,← sum_mul,coord]
  rw [sum_comm, PiLp.norm_sq_eq_of_L2]
  simp only [b.sum_sq_inner_right]

end Sketch
end BGT.Gap.Power.Rotations
