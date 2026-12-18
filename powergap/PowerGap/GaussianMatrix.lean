/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EvenField

/-! One Gaussian tensor realizes a standard vector at every unit input. The cross covariance of two evaluations is exactly the inner product of those inputs. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace TensorProduct
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace (F ⊗[ℝ] X)] [BorelSpace (F ⊗[ℝ] X)]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)
  {z w : X} {H : F → E}

def evaluationPair (z w : X) (P : F ⊗[ℝ] X) := (mat P z,mat P w)

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (F ⊗[ℝ] X)]
  [BorelSpace (F ⊗[ℝ] X)] in
theorem evaluationPair_cont (z w : X) :
    Continuous (evaluationPair (F := F) z w) := by unfold evaluationPair; fun_prop

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (F ⊗[ℝ] X)]
  [BorelSpace (F ⊗[ℝ] X)] [FiniteDimensional ℝ F] [FiniteDimensional ℝ X] in
theorem pair_noise (p : ‖z‖ = 1) (q : ‖w‖ = 1) :
    ⟪z,w⟫^2+√(1-⟪z,w⟫^2)^2 = 1 := by
  have l : |⟪z,w⟫| ≤ 1 := (norm_inner_le_norm (𝕜 := ℝ) z w).trans (by rw [p,q,mul_one])
  have h := pow_le_one₀ (abs_nonneg _) l (n := 2)
  rw [sq_abs] at h
  rw [Real.sq_sqrt (sub_nonneg.mpr h),add_sub_cancel]

theorem char_matrix (p : ‖z‖ = 1) (q : ‖w‖ = 1) (x y : F) :
    charPair ((stdGaussian (F ⊗[ℝ] X)).map (evaluationPair z w)) x y = pairForm ⟪z,w⟫ x y := by
  rw [charPair_map (evaluationPair_cont z w).measurable]
  have e (i : F ⊗[ℝ] X) : ⟪i,x ⊗ₜ[ℝ] z⟫ + ⟪i,y ⊗ₜ[ℝ] w⟫ =
      ⟪i,x ⊗ₜ[ℝ] z+y ⊗ₜ[ℝ] w⟫ := (inner_add_right i _ _).symm
  simp only [evaluationPair,mat_inner,e]
  rw [phase_one,pairForm,norm_add_sq_real,inner_tmul,norm_tmul,norm_tmul,p,q]
  congr 2
  ring

theorem matrix_law (p : ‖z‖ = 1) (q : ‖w‖ = 1) :
    MeasurePreserving (evaluationPair z w) (stdGaussian (F ⊗[ℝ] X))
      (corrMeasure F ⟪z,w⟫ (√(1-⟪z,w⟫^2))) :=
  corr_pair_preserving (evaluationPair_cont z w).measurable
    (pair_noise p q) (char_matrix p q)

theorem matrix_bound (c : Continuous H) (b : ∀ x, ‖H x‖ ≤ 1) (p : ‖z‖ = 1) (q : ‖w‖ = 1) :
    (∫ P : F ⊗[ℝ] X, ⟪offMean (evenField H) (mat P z),offMean (evenField H) (mat P w)⟫
      ∂stdGaussian (F ⊗[ℝ] X)) ≤ ⟪z,w⟫^4+(⟪z,w⟫^2/2)*arraySq (secondArray e H) :=
  (pair_avg (SquareField.bounded (evenField_cont c) (evenField_bound b)).off
    (pair_noise p q) (matrix_law p q)).le.trans (evenField_corr e c b (pair_noise p q)
      (sqrt_nonneg _))

end Sketch
end BGT.Gap.Power.Rotations
