/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TwinShift
public import PowerGap.GramCut

/-! Scalar coordinates of the inverse simultaneous action on all slots. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule

variable {I D E : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {b : OrthonormalBasis D ℝ E} {P Q : Submodule ℝ E} {q : Finset D}
  {J K : E →L[ℝ] E} {i : I}


variable {s : Finset I} (b : OrthonormalBasis D ℝ E) (V : Rot E)

def turn (T : (I → D) → ℝ) (x : I → D) := ∑ y, twinKernel b V x y * T y

omit [FiniteDimensional ℝ E] in
theorem turn_dot (T U : (I → D) → ℝ) :
    ∑ x, turn b V T x * turn b V U x = ∑ y, T y * U y := by
  have m := twin_bilinear b V (fun y z => T y*U z)
  simp only [turn,sum_mul_sum,smul_eq_mul] at *
  refine Eq.trans ?_ m
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun z _ => by ring

omit [FiniteDimensional ℝ E] in
theorem turn_energy (T : (I → D) → ℝ) : energy (turn b V T) = energy T := by
  simp only [energy,sq,turn_dot]

def rowTurn (s : Finset I) (T : (I → D) → ℝ) (x : s → D) (u : Vacant s → D) :=
  ∑ y, twinKernel b V x y * layout s T y u

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem turn_layout (s : Finset I) (T : (I → D) → ℝ) (x : s → D) :
    layout s (turn b V T) x = turn b V (rowTurn b V s T x) := by
  funext u
  rw [layout,turn,turn,← (splitSet s D).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [rowTurn,mul_sum,layout,twin_split]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [FiniteDimensional ℝ E] in
theorem turn_pair (s : Finset I) (T : (I → D) → ℝ) (x y : s → D) :
    pair (layout s (turn b V T)) (layout s (turn b V T)) x y =
      ∑ u, ∑ v, (twinKernel b V x u*twinKernel b V y v) * pair (layout s T) (layout s T) u v := by
  rw [pair,turn_layout,turn_layout,turn_dot]
  simp only [rowTurn,pair,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by ring

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
