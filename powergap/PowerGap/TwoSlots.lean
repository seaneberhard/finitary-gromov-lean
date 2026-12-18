/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TransposeBlocks

/-! The transpose reverses the order of a product on disjoint slots, with both operators still acting on the same distinguished space. -/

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

theorem reverse_pair (v : (I → D) → E) (h : Disjoint s t) :
    Reverses (block v s * block v t) (flippedBlock v t * flippedBlock v s) := by
  intro f g u w
  simp only [PiLp.inner_apply,mul_apply_eq_comp,block_apply,flippedBlock_apply,
    inner_sum,sum_inner,place_apply,real_inner_smul_left,real_inner_smul_right,Finset.sum_smul,
    exchange_outside h,exchange_outside h.symm,exchange_comm h]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [real_inner_comm (v a) (v (exchange t b x))]
  ring

end Sketch
end BGT.Gap.Power.Rotations
