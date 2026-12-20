/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RotationMean

/-! The exact twisted pair test on two independent uniform letters. The middle rotation is chosen using the degree-two comparison. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

def shifted (D : E →L[ℝ] E) (U Z : Rot E) := op Z * D * op U⁻¹

def squaredMean (a : Finset (Rot E)) := adjoint (rotMean a) * rotMean a

theorem shifted_dot (D : E →L[ℝ] E) (X Y U : Rot E) :
    ⟪point X, frame (shifted D U (X*U*Y⁻¹))⟫ = ⟪point Y,frame D⟫ := by
  rw [point,point,frame_inner,frame_inner,shifted,adj_op_inv,adj_op_inv,← mul_assoc,
    ← mul_assoc,← map_mul op,← mul_assoc,inv_mul_cancel_left,tau_comm,← mul_assoc,
    ← map_mul op,inv_mul_cancel_left]

theorem shifted_norm (D : E →L[ℝ] E) (U Z : Rot E) :
    ‖frame (shifted D U Z)‖ = ‖frame D‖ := by
  rw [shifted,frame_right,frame_left]

theorem mean_cross (a : Finset (Rot E)) (U : Rot E) :
    (𝔼 X ∈ a, 𝔼 Y ∈ a, ⟪frame (rotMean a),frame (shifted (rotMean a) U (X*U*Y⁻¹))⟫) =
      tau (squaredMean a * spun (squaredMean a) U) := by
  let D := rotMean a
  let L := D * op U⁻¹
  have w (X : Rot E) : (𝔼 Y ∈ a, ⟪frame D,frame (shifted D U (X*U*Y⁻¹))⟫) =
      tau (adjoint D * op X * (op U * adjoint D * L)) := by
    rw [← show (𝔼 Y ∈ a, tau ((adjoint D * op X * op U) * op Y⁻¹ * L)) =
      tau (adjoint D * op X * (op U * adjoint D * L)) by
        rw [mean_adjoint]; simp only [D,mul_assoc]]
    apply expect_congr rfl
    intro Y _
    simp only [shifted,frame_inner,map_mul op,mul_assoc,L]
  change (𝔼 X ∈ a, 𝔼 Y ∈ a, ⟪frame D,frame (shifted D U (X*U*Y⁻¹))⟫) = _
  simp_rw [w]
  rw [mean_linear]
  simp only [squaredMean,spun,adj_op_inv,D,L,mul_assoc]

def pairTest (a : Finset (Rot E)) (U : Rot E) (p : Rot E × Rot E) :=
  2*(1+meanScore a)*(⟪point p.1,frame (rotMean a)⟫ + ⟪point p.2,frame (rotMean a)⟫) -
    2*meanScore a - 2*⟪frame (rotMean a),frame (shifted (rotMean a) U (p.1*U*p.2⁻¹))⟫

theorem mean_test (h : a.Nonempty) (U : Rot E) :
    (𝔼 p ∈ a ×ˢ a, pairTest a U p) = 4*(1+meanScore a)*meanScore a - 2*meanScore a -
      2*tau (squaredMean a * spun (squaredMean a) U) := by
  rw [expect_product]
  simp only [pairTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,mean_id,
    mean_cross]
  ring

theorem small_square (h : a.Nonempty) : ‖squaredMean a‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [adjoint.norm_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (small_rotMean h)).trans (small_rotMean h)

theorem square_adj (a : Finset (Rot E)) : adjoint (squaredMean a) = squaredMean a := by
  rw [squaredMean,transpose_mul,adjoint_adjoint]

theorem shifted_close (h : ‖D‖ ≤ 1) (U : Rot E) (p : ‖op X - op Z‖ ≤ ε) :
    ‖frame (shifted D U X) - frame (shifted D U Z)‖ ≤ ε := by
  rw [← frame_sub,shifted,shifted,← sub_mul,← sub_mul,frame_right]
  exact (frame_small _).trans ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h).trans p))

theorem shifted_error (h : ‖D‖ ≤ 1) (U : Rot E) (p : ‖op X - op Z‖ ≤ ε)
    (k : ‖T‖ ≤ 1) :
    |⟪frame T, frame (shifted D U X)⟫ - ⟪frame T, frame (shifted D U Z)⟫| ≤ ε := by
  erw [← inner_sub_right (𝕜 := ℝ) (frame T) (frame (shifted D U X)) (frame (shifted D U Z)),
    real_inner_comm]
  exact (inner_estimate _ ((frame_small T).trans k)).trans (shifted_close h U p)

end Sketch
end BGT.Gap.Power.Rotations
