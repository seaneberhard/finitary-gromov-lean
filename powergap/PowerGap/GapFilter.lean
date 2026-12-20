/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SieveLevels

/-! A gap in scalar traces and the same gap for all the relevant powers allow a degree-two test on pairs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {δ ε : ℝ} {L l k t e j m n i a z : ℕ}
  {I : Type} {S : Finset I} {R : I → Rot E} {D : Finset (Rot E)}

set_option exponentiation.threshold 25000000

abbrev GapAt (t e i : ℕ) (D : Finset (Rot E)) (J : E →L[ℝ] E) :=
  Early D J (arcThreshold t e) (invPower t (i+2))

theorem gap_room (big : 6000001 ≤ t) (i : ℕ) :
    invPower t (i+2)+8*invPower t (i+2) ≤ invPower t (i+1) := by
  linarith only [invPower_gain big (by omega : i+1 < i+2) (by norm_num : (9:ℝ) ≤ 6000001)]

theorem gap_tiny (big : 6000001 ≤ t) (i : ℕ) : 2*invPower t (i+2) < 1 := by
  linarith only [invPower_tiny big (by omega : 1 ≤ i+2)]

end Sketch
end BGT.Gap.Power.Rotations
