/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewCut

/-! Skew-adjoint units, their products and the splitting of a skew operator according to commutation with a unit. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {J K Y Z : E →L[ℝ] E} {s : Finset I} {A : I → Rot E}
  {ε : ℝ}

structure Imaginary (J : E →L[ℝ] E) : Prop where
  skew : adjoint J = -J
  square : J*J = -1

def Central (s : Finset I) (A : I → Rot E) (J : E →L[ℝ] E) : Prop :=
  ∀ i ∈ s, J*op (A i) = op (A i)*J

theorem Imaginary.gram (j : Imaginary J) : adjoint J*J = 1 := by
  rw [j.skew,neg_mul,j.square,neg_neg]

theorem Imaginary.norm (j : Imaginary J) : ‖J‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← norm_gram,j.gram,one_pow]
  exact opNorm_le_bound _ zero_le_one fun v => by simp

theorem Imaginary.pair (j : Imaginary J) (k : Imaginary K) (anti : J*K = -(K*J)) :
    Imaginary (J*K) := by
  constructor
  · rw [transpose_mul,j.skew,k.skew,neg_mul_neg,anti,neg_neg]
  rw [← mul_assoc,mul_assoc J K J,show K*J = -(J*K) by rw [anti,neg_neg],
    mul_neg,← mul_assoc J J K,j.square,neg_one_mul,neg_neg,k.square]

omit [FiniteDimensional ℝ E] in
theorem Central.pair (a : Central s A J) (b : Central s A K) : Central s A (J*K) := by
  intro i hi
  rw [mul_assoc,b i hi,← mul_assoc,a i hi,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem Central.fixed (a : Central s A J) : Fixed s A J 0 :=
  fun i hi => by simp [commError,a i hi]

omit [FiniteDimensional ℝ E] in
theorem comm_two (h : Y*J = -(J*Y)) (k : Y*K = -(K*Y)) : Y*(J*K) = J*K*Y := by
  rw [← mul_assoc,h,neg_mul,mul_assoc,k,mul_neg,neg_neg,mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem half_sum (Y Z : E →L[ℝ] E) :
    ((2:ℝ)⁻¹ • (Y + -Z)) + ((2:ℝ)⁻¹ • (Y+Z)) = Y := by
  have eq : (Y + -Z) + (Y + Z) = (2:ℝ) • Y := by rw [two_smul]; abel
  rw [← smul_add,eq,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]

omit [FiniteDimensional ℝ E] in
theorem half_norm (y : ‖Y‖ ≤ 1) (z : ‖Z‖ ≤ 1) :
    ‖(2:ℝ)⁻¹ • (Y+Z)‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith [norm_add_le Y Z]

omit [FiniteDimensional ℝ E] in
theorem Fixed.half (y : Fixed s A Y ε) (z : Fixed s A Z ε) :
    Fixed s A ((2:ℝ)⁻¹ • (Y+Z)) ε := by
  intro i hi
  rw [commError_smul,abs_of_nonneg (by norm_num)]
  linarith [commError_add (y _ hi) (z _ hi)]

omit [FiniteDimensional ℝ E] in
theorem Fixed.neg (y : Fixed s A Y ε) : Fixed s A (-Y) ε := by
  intro i hi
  rw [commError_neg]
  exact y i hi

theorem skew_half (y : adjoint Y = -Y) (z : adjoint Z = -Z) :
    adjoint ((2:ℝ)⁻¹ • (Y+Z)) = -((2:ℝ)⁻¹ • (Y+Z)) := by
  rw [map_smulₛₗ,map_add,y,z]
  simp [add_comm]

theorem symm_half (Y : E →L[ℝ] E) :
    (((2:ℝ)⁻¹ • (Y+adjoint Y)) : E →L[ℝ] E).toLinearMap.IsSymmetric := by
  apply isSelfAdjoint_iff_isSymmetric.mp
  rw [IsSelfAdjoint,star_eq_adjoint]
  rw [map_smulₛₗ,map_add,adjoint_adjoint,add_comm]
  simp

end BGT.Gap.Power.Rotations
