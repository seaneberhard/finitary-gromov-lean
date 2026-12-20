/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedMean

/-! Control of the rounded pair test by a square completion on each fibre. -/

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

def flatTest (a : Finset (Rot E)) (U Z X : Rot E) :=
  2*(1+meanScore a)*
    (⟪point X,frame (rotMean a)⟫ + ⟪point X,frame (shifted (rotMean a) U Z)⟫) -
    2*meanScore a - 2*⟪frame (rotMean a),frame (shifted (rotMean a) U Z)⟫

theorem round_pair (h : a.Nonempty) (p : 0 ≤ ε)
    (z : ‖op (X*U*Y⁻¹) - op Z‖ ≤ ε) :
    pairTest a U (X,Y) ≤ flatTest a U Z X + 6*ε := by
  have α := shifted_error (small_rotMean h) U z (norm_op X)
  change |⟪point X,_⟫ - ⟪point X,_⟫| ≤ ε at α
  rw [shifted_dot] at α
  have β := shifted_error (small_rotMean h) U z (small_rotMean h)
  simp only [pairTest,flatTest]
  linarith only [(abs_le.mp β).1,mul_le_mul_of_nonneg_left (abs_le.mp α).2
    (show 0 ≤ 2*(1+meanScore a) by linarith only [meanScore_nonneg a]),
    mul_le_mul_of_nonneg_right (meanScore_le h) p]

theorem test_complete {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X Y Z : H) (r : ℝ) (n : ‖Y‖ = ‖Z‖) :
    2*r*(⟪X,Y⟫ + ⟪X,Z⟫) - 2*‖Y‖^2 - 2*⟪Y,Z⟫ ≤ r^2*‖X‖^2 := by
  have p := sq_nonneg ‖r • X - (Y+Z)‖
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_right,real_inner_smul_left,
    real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← n] at p
  linarith only [p]

theorem flat_bound (a : Finset (Rot E)) (U Z : Rot E) (h : b.Nonempty) :
    (𝔼 X ∈ b, flatTest a U Z X) ≤ (1+meanScore a)^2*meanScore b := by
  simp only [flatTest,expect_sub_distrib,← mul_expect,expect_add_distrib,expect_const h,mean_dot]
  exact test_complete _ _ _ _ (shifted_norm (rotMean a) U Z).symm

end Sketch
end BGT.Gap.Power.Rotations
