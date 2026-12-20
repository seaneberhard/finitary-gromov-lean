/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AlmostFixedCount

/-! The normalized Hilbert-Schmidt distance is bi-invariant. Near equality of conjugates is exactly a small displacement under conjugation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped ComplexConjugate
variable [FiniteDimensional ℝ E] {X Y M N T A J K H S Z : E →L[ℝ] E}
  {U : Rot E} {s : ℝ} {k j m L : ℕ}

open scoped commutatorElement
variable {V W : Rot E} {ε : ℝ}

open TensorProduct

open Submodule
variable {P Q : Submodule ℝ E}

set_option exponentiation.threshold 25000000
variable {n t : ℕ}

variable {x y z : E} {r δ : ℝ}

def point (U : Rot E) := frame (op U)

def separation (U V : Rot E) := ‖point U - point V‖

def turn (W U : Rot E) := U*W*U⁻¹

theorem separation_eq (U V : Rot E) : separation U V = ‖frame (op U-op V)‖ := by
  rw [separation,point,point,frame_sub]

theorem separation_symm (U V : Rot E) : separation U V = separation V U := norm_sub_rev _ _

theorem separation_tri (U V W : Rot E) :
    separation U W ≤ separation U V + separation V W :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem separation_left (U V W : Rot E) :
    separation (U*V) (U*W) = separation V W := by
  rw [separation_eq,map_mul op,map_mul op,← mul_sub,frame_left,separation_eq]

theorem separation_right (U V W : Rot E) :
    separation (V*U) (W*U) = separation V W := by
  rw [separation_eq,map_mul op,map_mul op,← sub_mul,frame_right,separation_eq]

theorem separation_turn (U V W : Rot E) :
    separation (turn V U) (turn W U) = separation V W := by
  rw [turn,turn,separation_right,separation_left]

omit [FiniteDimensional ℝ E] in
theorem turn_inv (U V : Rot E) : turn (turn V U) U⁻¹ = V := by
  rw [turn,turn,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

omit [FiniteDimensional ℝ E] in
theorem turn_mul (U V W : Rot E) : turn (turn W V) U = turn W (U*V) := by
  rw [turn,turn,turn,mul_inv_rev]
  simp only [mul_assoc]

theorem turn_relative (U V W : Rot E) :
    ‖adRot W (point (U⁻¹*V))-point (U⁻¹*V)‖ = separation (turn W U) (turn W V) := by
  rw [point,ad_word]
  change separation (W*(U⁻¹*V)*W⁻¹) (U⁻¹*V) = _
  rw [← separation_right W,mul_assoc _ W⁻¹,inv_mul_cancel,mul_one,
    ← separation_right ((U⁻¹*V)⁻¹),mul_assoc W,mul_inv_cancel,mul_one]
  change separation W (turn W (U⁻¹*V)) = _
  rw [← separation_turn U W,turn_mul,mul_inv_cancel_left]

theorem separation_le (U V : Rot E) : separation U V ≤ ‖op U-op V‖ := by
  rw [separation_eq]
  exact frame_small _

theorem op_le_separation [Nontrivial E] (U V : Rot E) :
    ‖op U-op V‖ ≤ √(dR E)*separation U V := by
  rw [separation_eq]
  exact frame_large _

omit [FiniteDimensional ℝ E] in
theorem trace_turn (W U : Rot E) : tau (op (turn W U)) = tau (op W) := by
  rw [turn,map_mul op,tau_comm,← map_mul op,inv_mul_cancel_left]

theorem point_unit [Nontrivial E] (U : Rot E) : ‖point U‖ = 1 := frame_unit _

end Sketch
end BGT.Gap.Power.Rotations
