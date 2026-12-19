/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RayErrors

/-! An energy test after rounding a twisted product to its nearest center. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K B C : E →L[ℝ] E}
  {U V : Rot E} {x y z : E} {law : Law E} {t : ℕ}

set_option exponentiation.threshold 1200000

variable {a b c : Finset (Rot E)} {D M T : E →L[ℝ] E} {X Y Z : Rot E}
  {δ ε l u r v : ℝ}

def rayFlatTest (P : Submodule ℝ E) (a : Finset (Rot E)) (U Z X : Rot E) :=
  2*(⟪point X,frame (rayMean P a)⟫ + ⟪point X,frame (shifted (rayMean P a) U Z)⟫) -
    2*rayScore P a - 2*⟪frame (rayMean P a),frame (shifted (rayMean P a) U Z)⟫

theorem ray_round (P : Submodule ℝ E) (h : a.Nonempty)
    (z : ‖op (X*U*Y⁻¹) - op Z‖ ≤ ε) :
    rayTest P a U (X,Y) ≤ rayFlatTest P a U Z X + 4*ε := by
  have α := shifted_error (rayMean_small P h) U z (norm_op X)
  change |⟪point X,_⟫ - ⟪point X,_⟫| ≤ ε at α
  rw [shifted_dot] at α
  have β := shifted_error (rayMean_small P h) U z (rayMean_small P h)
  simp only [rayTest,rayFlatTest]
  linarith only [(abs_le.mp β).1,(abs_le.mp α).2]

theorem ray_flat (h : b.Nonempty) (P : Submodule ℝ E) (Z : Rot E)
    (small : 10^10*(rayScore P a+exceptionalRatio P)^2 ≤ rayScore P a)
    (mix : ‖frame (P.starProjection*op U*adjoint (rayMean P a))‖^2 ≤
      4*rayScore P a*(rayScore P a+exceptionalRatio P)) :
    (𝔼 X ∈ b, rayFlatTest P a U Z X) ≤ rayScore P b + rayScore P a/10000 := by
  have z := ray_shift_error h P Z small mix
  have t := test_complete (frame (rayMean P b)) _ _ 1 (shifted_norm (rayMean P a) U Z).symm
  simp only [rayFlatTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,mean_dot]
  rw [ray_dot P a b,ray_dot_split P (rotMean b) (shifted (rayMean P a) U Z)]
  change _ ≤ ‖frame (rotMean b * Pᗮ.starProjection)‖^2 + _
  change _ ≤ 1^2 * ‖frame (rotMean b * Pᗮ.starProjection)‖^2 at t
  unfold rayScore rayMean at *
  linarith only [z,t]

end Sketch
end BGT.Gap.Power.Rotations
