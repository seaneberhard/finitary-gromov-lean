/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramBound
public import PowerGap.UniformSample

/-! A quadratic score whose average on a fibre is bounded by its squared barycentre. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

variable {A B V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open ContinuousLinearMap

variable [FiniteDimensional ℝ V] {p : Pool A} {T D : A → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem predict (p : Pool A) (x : A → V) (v z : V) (L : V →L[ℝ] V) :
    p.avg (fun i => ‖L (x i-v)‖^2 - ‖L (x i)-z‖^2) ≤ ‖L (p.avg x-v)‖^2 := by
  let w := z-L v
  have h : (fun i => ‖L (x i-v)‖^2 - ‖L (x i)-z‖^2) =
      (fun i => 2*⟪w,L (x i-v)⟫ - ‖w‖^2) := by
    funext i
    rw [show L (x i)-z = L (x i-v)-w by rw [map_sub]; unfold w; abel,
      norm_sub_sq_real,real_inner_comm]
    ring
  rw [h,p.sub,p.mul,p.const,p.right]
  have e : p.avg (fun i => L (x i-v)) = L (p.avg x-v) := by
    change p.avg (fun i => L.toLinearMap (x i-v)) = _
    rw [p.lin,p.sub,p.const]
    rfl
  rw [e]
  linarith only [twice_dot w (L (p.avg x-v))]

def score (P : ℝ) (v : V) (L : V →L[ℝ] V) (x z : V) : ℝ :=
  P^2*(‖v‖^2 + 2*⟪v,x-v⟫) +
    2*P*(‖L (x-v)‖^2 - ‖L x-z‖^2) - ‖gramVec L (x-v)‖^2

theorem fibre_score (p : Pool A) (x : A → V) (v z : V) (L : V →L[ℝ] V)
    {P : ℝ} (hP : 0 ≤ P) :
    p.avg (fun i => score P v L (x i) z) ≤ P^2*‖p.avg x‖^2 := by
  let y := fun i => x i-v
  have e : p.avg y = p.avg x-v := by rw [show y = (fun i => x i-v) from rfl,p.sub,p.const]
  have u : p.avg (fun i => gramVec L (y i)) = gramVec L (p.avg x-v) := by
    change p.avg (fun i => (adjoint L).toLinearMap (L.toLinearMap (y i))) = _
    rw [p.lin,p.lin,e]
    rfl
  have b := p.size (fun i => gramVec L (y i))
  rw [u] at b
  have c := twice_dot (P • (p.avg x-v)) (gramVec L (p.avg x-v))
  rw [real_inner_smul_left,norm_smul,Real.norm_of_nonneg hP,mul_pow,gramVec,
    adjoint_inner_right,real_inner_self_eq_norm_sq] at c
  have d := mul_le_mul_of_nonneg_left (predict p x v z L) (show 0 ≤ 2*P by positivity)
  have a := congrArg (fun r : ℝ => P^2*r) (norm_add_sq_real v (p.avg x-v))
  rw [add_sub_cancel] at a
  unfold score
  rw [p.sub,p.add,p.mul,p.add,p.const,p.mul,p.right,p.sub,p.const,p.mul]
  unfold y at b
  unfold gramVec at *
  linarith only [a,b,c,d]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
