/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LinearSample
public import PowerGap.ScoreChoice

/-! The expected linear prediction score records a definite fraction of the variance. -/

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
variable {r : ℝ} {n : ℕ} {x : B → V} {z : Batch A n → B → V}

def floorScore (P n r : ℝ) (v x : V) :=
  P^2*(‖v‖^2 + 2*⟪v,x-v⟫) + (2*P*n)*(‖x-v‖^2 - r/16) - 1600*n^2*r

theorem Preserves.floor (h : Preserves p T) (v x : V) (z : Batch A n → V)
    {P : ℝ} (hp : 0 ≤ P)
    (size : ‖x-v‖^2 ≤ 16*r) (drift : ‖(p.avg T) (x-v)‖^2 ≤ r/32)
    (fit : (p.batch n).avg (fun b => ‖acc (subtractMean p T) n b x-z b‖^2) ≤ n*r/32) :
    floorScore P n r v x ≤
      (p.batch n).avg (fun b => score P v (acc (subtractMean p T) n b) x (z b)) := by
  have a := (h.center.fourth (x-v) n).trans (mul_le_mul_of_nonneg_left size (by positivity))
  have b := mul_le_mul_of_nonneg_left drift (show 0 ≤ 2*P*n by positivity)
  have c := mul_le_mul_of_nonneg_left fit (show 0 ≤ 2*P by positivity)
  unfold score floorScore
  rw [Pool.sub,Pool.add,Pool.const,Pool.mul,Pool.sub,h.linear]
  linarith only [a,b,c]

omit [FiniteDimensional ℝ V] in
theorem floor_total (q : Pool B) (x : B → V) (hr : 0 < r) (hn : 0 < n)
    (spread : r/8 ≤ q.avg (fun i => ‖x i-q.avg x‖^2)) :
    (80000*(n:ℝ))^2*(‖q.avg x‖^2+r/4000000) + (80000*(n:ℝ))^2*r/10000000 <
      q.avg (fun i => floorScore (80000*n) n r (q.avg x) (x i)) := by
  have e := mul_le_mul_of_nonneg_left spread (show 0 ≤ (n:ℝ)^2 by positivity)
  have b : 0 < (n:ℝ)^2*r := by positivity
  unfold floorScore
  rw [q.sub,q.const,q.add,q.mul,q.add,q.const,q.mul,q.right,q.centered,inner_zero_right,
    q.mul,q.sub,q.const]
  linarith only [b,e]

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
