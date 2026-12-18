/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.BlockProducts

/-! Reverse a product on four disjoint input slots by transposing only its common output. -/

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

set_option maxHeartbeats 1200000 in
theorem reverse_four {p : Finset I} (v : (I → D) → E) (a : Disjoint s t)
    (b : Disjoint s r) (c : Disjoint t r) (d : Disjoint s p) (e : Disjoint t p)
    (f : Disjoint r p) :
    Reverses (block v s * (block v t * (block v r * block v p)))
      (flippedBlock v p * (flippedBlock v r * (flippedBlock v t * flippedBlock v s))) := by
  intro X Y u w
  simp only [PiLp.inner_apply,mul_apply_eq_comp,block_apply,flippedBlock_apply,
    inner_sum,sum_inner,place_apply,real_inner_smul_left,real_inner_smul_right,Finset.sum_smul,
    exchange_outside a,exchange_outside a.symm,exchange_outside b,exchange_outside b.symm,
    exchange_outside c,exchange_outside c.symm,exchange_outside d,exchange_outside d.symm,
    exchange_outside e,exchange_outside e.symm,exchange_outside f,exchange_outside f.symm,
    exchange_comm a,exchange_comm b,exchange_comm c,exchange_comm d,exchange_comm e,exchange_comm f]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
    arg 2; ext j
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [real_inner_comm (v i) (v (exchange t j x)),real_inner_comm (v j) (v (exchange r k x)),
    real_inner_comm (v k) (v (exchange p l x))]
  ring

end Sketch
end BGT.Gap.Power.Rotations
