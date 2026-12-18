/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CenteredSum

/-! One step for the fourth moment. The mixed terms with a single centered operator vanish before the other terms are bounded. -/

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
theorem twice_dot (x y : V) : 2*⟪x,y⟫ ≤ ‖x‖^2 + ‖y‖^2 := by
  have h := norm_sub_sq_real x y
  linarith only [h,sq_nonneg ‖x-y‖]

omit [FiniteDimensional ℝ V] in
theorem three_square (x y z : V) :
    ‖x+y+z‖^2 ≤ 4*‖x‖^2 + 4*‖y‖^2 + 2*‖z‖^2 := by
  have a := twice_dot x y
  have b := twice_dot (x+y) z
  rw [norm_add_sq_real] at b
  rw [norm_add_sq_real,norm_add_sq_real]
  linarith only [a,b]

def gramVec (B : V →L[ℝ] V) (x : V) := adjoint B (B x)

theorem gram_step (B Y : V →L[ℝ] V) (x : V) :
    ‖gramVec (B+Y) x‖^2 ≤
      (‖gramVec B x‖^2 + 2*⟪gramVec B x,adjoint B (Y x)⟫ +
        2*⟪gramVec B x,adjoint Y (B x)⟫) +
      (‖B x‖^2 + ‖B (gramVec Y x)‖^2 +
        4*‖adjoint B (Y x)‖^2 + 4*‖adjoint Y (B x)‖^2 + 2*‖gramVec Y x‖^2) := by
  let c := adjoint B (Y x)
  let u := adjoint Y (B x)
  have e : gramVec (B+Y) x = gramVec B x + (c+u+gramVec Y x) := by
    simp only [gramVec,c,u,map_add,add_apply]
    abel
  have h : 2*⟪gramVec B x,gramVec Y x⟫ ≤ ‖B x‖^2 + ‖B (gramVec Y x)‖^2 := by
    rw [gramVec,adjoint_inner_left]
    exact twice_dot _ _
  rw [e,norm_add_sq_real,inner_add_right,inner_add_right]
  dsimp [c,u]
  linarith only [h,three_square (adjoint B (Y x)) (adjoint Y (B x)) (gramVec Y x)]

theorem Centered.step (h : Centered p D) (B : V →L[ℝ] V) (x : V) :
    p.avg (fun a => ‖gramVec (B+D a) x‖^2) ≤
      ‖gramVec B x‖^2 + p.avg (fun a =>
        ‖B x‖^2 + ‖B (gramVec (D a) x)‖^2 +
        4*‖adjoint B (D a x)‖^2 + 4*‖adjoint (D a) (B x)‖^2 + 2*‖gramVec (D a) x‖^2) := by
  refine (p.mono (fun a _ => gram_step B (D a) x)).trans_eq ?_
  rw [p.add,p.add,p.add,p.const,p.mul,p.mul,p.right,p.right]
  have v : p.avg (fun a => adjoint B (D a x)) = 0 := by
    exact (p.lin (adjoint B).toLinearMap (fun a => D a x)).trans (by rw [h.on_vec,map_zero])
  rw [v,h.star.on_vec,inner_zero_right]
  ring

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
