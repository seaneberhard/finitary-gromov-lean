/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LiftRigid

/-! The group commutator agrees to second order with the matrix bracket of the two displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}
def back (U : Rot E) (A : E →L[ℝ] E) := adjoint (op U) * A * op U

def lieDelta (A B : E →L[ℝ] E) := A*B-B*A

def bracketEntry (A B : E →L[ℝ] E) (x z : E) (R S : Rot E) :=
  ⟪lieDelta (back R A) (back S B) x, z⟫


variable {h : ℝ}

theorem reverse_adj (U : Rot E) : adjoint (op U) = op U⁻¹ := counit _

omit [FiniteDimensional ℝ E] in
theorem pulse_norm_mul (A : E →L[ℝ] E) (U : Rot E) :
    ‖A * op U‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_op U))

theorem back_bound (A : E →L[ℝ] E) (U : Rot E) : ‖back U A‖ ≤ ‖A‖ := by
  unfold back
  rw [reverse_adj]
  exact (pulse_norm_mul _ _).trans ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_op _)))

theorem back_sub (U : Rot E) (A B : E →L[ℝ] E) :
    back U (A-B) = back U A - back U B := by
  rw [back,back,back,mul_sub,sub_mul]

theorem shift_back (U V : Rot E) :
    op (U⁻¹*V*U)-1 = back U (op V-1) := by
  rw [back_sub,back,back,reverse_adj,mul_one,← map_mul, ← map_mul, ← map_mul,
    inv_mul_cancel,map_one]

omit [FiniteDimensional ℝ E] in
theorem lie_span (a : ‖A‖ ≤ h) (b : ‖B‖ ≤ h) : ‖lieDelta A B‖ ≤ 2*h^2 := by
  have hp := (norm_nonneg A).trans a
  rw [lieDelta, two_mul, sq]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul a b (norm_nonneg _) hp))
    ((norm_mul_le _ _).trans (mul_le_mul b a (norm_nonneg _) hp)))

omit [FiniteDimensional ℝ E] in
theorem shifted_commutator (U V : Rot E) :
    op (U*V*U⁻¹*V⁻¹)-1 = lieDelta (op U-1) (op V-1) * op U⁻¹ * op V⁻¹ := by
  have p : lieDelta (op U-1) (op V-1) = op U * op V - op V * op U := by
    simp only [lieDelta,sub_mul,mul_sub,one_mul,mul_one]
    abel
  rw [p, sub_mul,sub_mul,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul,
    mul_inv_cancel_right,mul_inv_cancel,map_one]

theorem shift_inverse (U : Rot E) : ‖op U⁻¹-1‖ = ‖op U-1‖ := by
  rw [← adjoint.norm_map (op U-1),map_sub,adjoint_one, reverse_adj]

theorem pulse_remainder (a : ‖op U-1‖ ≤ h) (b : ‖op V-1‖ ≤ h) :
    ‖op (U*V*U⁻¹*V⁻¹)-1‖ ≤ 2*h^2 ∧
    ‖(op (U*V*U⁻¹*V⁻¹)-1)-lieDelta (op U-1) (op V-1)‖ ≤ 4*h^3 := by
  let C := lieDelta (op U-1) (op V-1)
  have hp := (norm_nonneg _).trans a
  have c : ‖C‖ ≤ 2*h^2 := lie_span a b
  have m := (pulse_norm_mul C U⁻¹).trans c
  rw [shifted_commutator]
  refine ⟨(pulse_norm_mul _ _).trans m,?_⟩
  have z : C*op U⁻¹*op V⁻¹-C = C*op U⁻¹*(op V⁻¹-1) + C*(op U⁻¹-1) := by
    rw [mul_sub,mul_sub,mul_one,mul_one,sub_add_sub_cancel]
  rw [z,show 4*h^3 = 2*h^2*h+2*h^2*h by ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul m ((shift_inverse _).le.trans b)
      (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul c ((shift_inverse _).le.trans a)
      (norm_nonneg _) (by positivity))))

end Sketch
end BGT.Gap.Power.Rotations
