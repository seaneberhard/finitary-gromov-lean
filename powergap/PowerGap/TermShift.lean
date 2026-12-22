/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LengthScales
public import PowerGap.TermRange

/-! Enlarge the window for the outstanding word transfers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} 
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

omit [FiniteDimensional ℝ E] in
theorem terminal_shift (one : 1 ∈ D) :
    (((D^orbitLength t q j)^8)^(lastHorizon t)) ⊆
      (D^orbitLength t q (j+t^806640))^8 := by
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply pow_subset_pow_right one
  unfold orbitLength lastHorizon
  rw [← Nat.mul_assoc _ 8,Nat.mul_right_comm _ 8,Nat.mul_right_comm _ (q+1),← pow_add]
  exact Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right (q+1)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

end Sketch
end BGT.Gap.Power.Rotations
