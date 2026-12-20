/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SignedNoise

/-! Drift and noise estimates for a product of independent signed conjugates. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}

def leftAction (Y : Rot E) : Rot (E ⊗[ℝ] E) := congrIsometry Y (1 : Rot E)

theorem left_vec (Y : Rot E) (M : E →L[ℝ] E) :
    leftAction Y (vec M) = vec (op Y*M) := by
  apply mat_injective
  ext y
  rw [mat_vec]
  have e := mat_action Y (1 : Rot E) (vec M) y
  rw [mat_vec] at e
  exact e

theorem left_vector (Y Z : Rot E) :
    vector (Y*Z)-vector Y = leftAction Y (vector Z) := by
  rw [vector_eq,vector_eq,vector_eq,← frame_sub,map_mul op,sub_sub_sub_cancel_right,
    frame,frame,map_smul,left_vec,mul_sub,mul_one]

abbrev data (law : Law E) := subtractMean (sample law) action

theorem signed_drift (law : Law E) (X Y : Rot E) :
    (sample law).avg (increment vector (signed X) (data law) (vector X) Y) =
      leftAction Y (((sample law).avg action) (vector X)) := by
  have a := (action_iso law).center.on_vec (vector X)
  unfold increment data
  simp only [left_vector,← action_vector]
  rw [Pool.sub,a,sub_zero]
  exact ((sample law).lin (leftAction Y).toLinearEquiv.toLinearMap
    (fun a => action a (vector X))).trans (congrArg (leftAction Y)
      ((sample law).apply action (vector X)))

theorem signed_error (law : Law E) (X Y : Rot E) (a : Draw E) :
    ‖increment vector (signed X) (data law) (vector X) Y a‖^2 ≤
      2*‖vector (Y*signed X a)-vector Y-action a (vector X)‖^2 +
      2*‖((sample law).avg action) (vector X)‖^2 := by
  rw [increment,data,subtractMean,sub_apply,sub_sub_eq_add_sub,add_sub_right_comm,norm_add_sq_real]
  linarith only [twice_dot (vector (Y*signed X a)-vector Y-action a (vector X))
    (((sample law).avg action) (vector X))]

theorem StepMix.localError (h : StepMix law r X) (size : ‖vector X‖^2 ≤ 4*r) :
    LocalError (sample law) (data law) (vector X) vector (signed X) r where
  start := sub_self _
  size := size
  drift Y := by
    rw [signed_drift,(leftAction Y).norm_map]
    exact h.drift size
  noise Y := by
    have b := (sample law).mono (fun a _ => signed_error law X Y a)
    rw [Pool.add,Pool.mul,Pool.const] at b
    linarith only [b,h.noise Y,h.drift size]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
