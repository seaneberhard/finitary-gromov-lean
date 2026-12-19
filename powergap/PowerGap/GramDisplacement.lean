/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCovariance
public import PowerGap.GramDistance

/-! Displacement of the reduced matrix under the simultaneous action. -/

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

omit [FiniteDimensional ℝ E] in
theorem reduced_motion {T : (I → D) → ℝ} (norm : energy T ≤ 1) (s : Finset I) :
    energy (fun x => reduced s T x - turn b V (reduced s T) x) ≤
      4*energy (fun x => T x - turn b V T x) := by
  rw [turn_reduced]
  let R := layout s T
  let S := layout s (turn b V T)
  have g : (fun x => reduced s T x - reduced s (turn b V T) x) =
      mirror (fun i j => pair R R i j - pair S S i j) := rfl
  rw [g,mirror_energy,← area_layout s (fun x => T x - turn b V T x)]
  exact mass_distance (T := R) (U := S) ((area_layout _ _).le.trans norm)
    ((area_layout _ _).le.trans ((turn_energy _ _ _).le.trans norm))

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
