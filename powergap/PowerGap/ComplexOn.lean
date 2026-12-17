/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.HighCut
public import PowerGap.Commutators

/-! Orthogonal complex structures on a subspace, extended by zero. Normalizing a skew operator above the cut preserves anticommutation exactly. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap Submodule

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {Y Q J K : E →L[ℝ] E} {g : ℝ}

structure ComplexOn (P : Submodule ℝ E) (J : E →L[ℝ] E) : Prop where
  skew : adjoint J = -J
  square : J * J = -P.starProjection
  supp : J * P.starProjection = J

theorem ComplexOn.left (a : ComplexOn P J) : P.starProjection*J = J := by
  have e := congrArg adjoint a.supp
  rw [transpose_mul,proj_adj,a.skew,mul_neg] at e
  exact neg_injective e

theorem ComplexOn.gram (a : ComplexOn P J) : adjoint J*J = P.starProjection := by
  rw [a.skew,neg_mul,a.square,neg_neg]

theorem ComplexOn.norm (a : ComplexOn P J) : ‖J‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← norm_gram,a.gram,one_pow]
  exact P.starProjection_norm_le

theorem ComplexOn.lift [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (a : ComplexOn P J) (L : E →ₗᵢ[ℝ] F) :
    ComplexOn (P.map L.toLinearMap) (liftOp L J) := by
  have neg (D : E →L[ℝ] E) : liftOp L (-D) = -liftOp L D := by
    ext v
    change L (-(D (down L v))) = -(L (D (down L v)))
    rw [map_neg]
  constructor
  · rw [lift_adjoint,a.skew,neg]
  · rw [← lift_mul,a.square,neg,lift_projection]
  · rw [← lift_projection,← lift_mul,a.supp]

theorem HighCut.skew (cut : HighCut (adjoint Y*Y) P Q g) (hy : adjoint Y = -Y) :
    ComplexOn P (Y*Q) := by
  have commute : Q*Y = Y*Q := cut.commutes (by rw [hy,neg_mul,neg_mul,mul_neg,mul_assoc])
  constructor
  · rw [transpose_mul,cut.adj,hy,mul_neg,commute]
  · calc
      _ = Q*Y*Y*Q := by rw [commute,mul_assoc (Y*Q)]
      _ = Q*(Y*Y)*Q := by rw [mul_assoc Q Y Y]
      _ = _ := by rw [← cut.normalize,hy,neg_mul,mul_neg,neg_mul,neg_neg]
  · rw [mul_assoc,cut.support]

theorem HighCut.anti (cut : HighCut (adjoint Y*Y) P Q g) (hy : adjoint Y = -Y)
    (anti : Y*J = -(J*Y)) :
    P.starProjection*J = J*P.starProjection ∧ Y*Q*J = -(J*(Y*Q)) := by
  have eq : adjoint Y*Y*J = J*(adjoint Y*Y) := by
    rw [hy,neg_mul,neg_mul,mul_neg,mul_assoc,anti,mul_neg,← mul_assoc Y J Y,
      anti,neg_mul,neg_neg,mul_assoc]
  refine ⟨cut.compatible eq,?_⟩
  rw [mul_assoc,cut.commutes eq,← mul_assoc,anti,neg_mul,mul_assoc]

end BGT.Gap.Power.Rotations
