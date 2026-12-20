/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlaneBlend

/-! Averaging over a reflection removes one commutator without enlarging the other errors. -/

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
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

def symmetrize (U : Rot E) (A : E →L[ℝ] E) := blend A (op U*A*op U)

omit [FiniteDimensional ℝ E] in
theorem symm_bound (U : Rot E) (A : E →L[ℝ] E) :
    ‖symmetrize U A‖ ≤ ‖A‖ :=
  blend_bound le_rfl (by rw [op_right,op_left])

omit [FiniteDimensional ℝ E] in
theorem symm_fixed (square : U*U = 1) (A : E →L[ℝ] E) :
    symmetrize U A * op U = op U * symmetrize U A := by
  have s : op U * op U = 1 := by rw [← map_mul,square,map_one]
  rw [symmetrize,blend,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,
    mul_assoc (op U*A),s,mul_one,← mul_assoc (op U) (op U*A),
    ← mul_assoc (op U) (op U),s,one_mul,add_comm]

omit [FiniteDimensional ℝ E] in
theorem symm_dist (square : U*U = 1) (err : commError A U ≤ δ) :
    ‖symmetrize U A - A‖ ≤ δ := by
  have h : A - symmetrize U A = ((1:ℝ)/2) • ((A*op U-op U*A)*op U) := by
    rw [symmetrize,blend,sub_mul,mul_assoc A,← map_mul,square,map_one,mul_one]
    module
  rw [norm_sub_rev,h,norm_smul,Real.norm_of_nonneg (by norm_num),op_right]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans err

omit [FiniteDimensional ℝ E] in
theorem symm_error (com : op V*op U = op U*op V) (A : E →L[ℝ] E) :
    commError (symmetrize U A) V ≤ commError A V := by
  have e : symmetrize U A*op V-op V*symmetrize U A =
      symmetrize U (A*op V-op V*A) := by
    simp only [symmetrize,blend,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,
      ← smul_sub,mul_sub,sub_mul]
    rw [mul_assoc (op U*A),← com,← mul_assoc (op U*A),mul_assoc (op U) A,
      ← mul_assoc (op V) (op U*A),← mul_assoc (op V) (op U),com,
      mul_assoc (op U) (op V)]
    abel_nf
  rw [commError,e]
  exact symm_bound _ _

end Sketch
end BGT.Gap.Power.Rotations
