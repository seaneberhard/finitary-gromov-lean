/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.VectorAverage

/-! A Gaussian matrix acting on all sign directions gives a finite sample. Its expected squared error has the second-degree term divided by twice the number of columns, plus the fourth-order remainder. -/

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

variable {D : Type} [Fintype D] [Nonempty D] [DecidableEq D] (b : OrthonormalBasis D ℝ X)

def signedSample (H : F → E) (P : F ⊗[ℝ] X) :=
  finiteAvg fun v => evenField H (mat P (signDirection b v))

omit [MeasurableSpace (F ⊗[ℝ] X)] [BorelSpace (F ⊗[ℝ] X)] [FiniteDimensional ℝ E]
  [Nonempty D] in
theorem sample_center (m : Integrable H (stdGaussian F)) (P : F ⊗[ℝ] X) :
    signedSample b H P-gaussMean H =
      finiteAvg fun v => offMean (evenField H) (mat P (signDirection b v)) := by
  simp only [signedSample,offMean,evenField_mean m,finiteAvg_sub]

omit [FiniteDimensional ℝ E] [DecidableEq D] in
theorem sample_pair_int (c : Continuous H) (w : ∀ x, ‖H x‖ ≤ 1) (u v : D → Bool) :
    Integrable (fun P : F ⊗[ℝ] X =>
      ⟪offMean (evenField H) (mat P (signDirection b u)),
       offMean (evenField H) (mat P (signDirection b v))⟫) (stdGaussian (F ⊗[ℝ] X)) := by
  have m := (SquareField.bounded (evenField_cont c) (evenField_bound w)).off
  exact pull_int (matrix_law (sign_unit b u) (sign_unit b v))
    (corr_pair_int m (pair_noise (sign_unit b u) (sign_unit b v)))

omit [FiniteDimensional ℝ E] in
theorem sample_error_int (c : Continuous H) (w : ∀ x, ‖H x‖ ≤ 1) :
    Integrable (fun P : F ⊗[ℝ] X => ‖signedSample b H P-gaussMean H‖^2)
      (stdGaussian (F ⊗[ℝ] X)) := by
  simp only [sample_center b (SquareField.bounded c w).int,finiteAvg_norm]
  exact expect_int fun i => expect_int (sample_pair_int b c w i)

theorem signed_variance (c : Continuous H) (w : ∀ x, ‖H x‖ ≤ 1) :
    (∫ P : F ⊗[ℝ] X, ‖signedSample b H P-gaussMean H‖^2 ∂stdGaussian (F ⊗[ℝ] X)) ≤
      3*((Fintype.card D:ℝ)⁻¹)^2+((Fintype.card D:ℝ)⁻¹/2)*arraySq (secondArray e H) := by
  let V := fun (u : D → Bool) (P : F ⊗[ℝ] X) => offMean (evenField H) (mat P (signDirection b u))
  simp only [sample_center b (SquareField.bounded c w).int]
  rw [vector_variance (v := V) (sample_pair_int b c w)]
  refine expect_le univ_nonempty fun i _ => ?_
  exact (expect_le_expect (fun j _ => matrix_bound e c w (sign_unit b i) (sign_unit b j))).trans
    (direction_average b i)

end Sketch
end BGT.Gap.Power.Rotations
