/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramArray

/-! A rectangular Gaussian matrix series has fourth trace controlled by its row and column Gram sums. This proof uses the quadratic variance bound once. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace ContinuousLinearMap TensorProduct
variable {I : Type} [Fintype I]
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (e : OrthonormalBasis I ℝ F)

def seriesAt (A : I → X →L[ℝ] Y) (g : F) := ∑ i, ⟪e i,g⟫ • A i

def fourthTrace (A : X →L[ℝ] Y) := ‖vec (leftGram A)‖^2

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem series_gram (A : I → X →L[ℝ] Y) (g : F) :
    vec (leftGram (seriesAt e A g)) = quadEval e (gramArray A) g := by
  apply TensorProduct.ext_iff_inner_right.mpr
  intro x y
  rw [← mat_inner,mat_vec,leftGram_self]
  simp only [seriesAt,_root_.sum_apply,_root_.smul_apply,quadEval,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,gramArray,twoCoord,
    ← mat_inner,mat_vec,ContinuousLinearMap.comp_apply,adjoint_inner_left]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem series_int (A : I → X →L[ℝ] Y) :
    Integrable (fun g => fourthTrace (seriesAt e A g)) (stdGaussian F) := by
  simp only [fourthTrace,series_gram]
  exact quad_sq_int e _

theorem series_four (A : I → X →L[ℝ] Y) :
    (∫ g, fourthTrace (seriesAt e A g) ∂stdGaussian F) ≤ ‖columns A‖^2+2*‖rows A‖^2 := by
  simp only [fourthTrace,series_gram]
  simpa only [gram_diagonal_sum,gram_array_sq] using quad_sq_le e (gramArray A)

theorem symmetric_four (A : I → X →L[ℝ] X) (s : ∀ i, adjoint (A i) = A i) :
    (∫ g, fourthTrace (seriesAt e A g) ∂stdGaussian F) ≤ 3*‖columns A‖^2 := by
  have a : rows A = columns A := by simp only [rows,s]
  refine (series_four e A).trans ?_
  rw [a]
  linarith

theorem fourthTrace_nonneg (A : X →L[ℝ] Y) : 0 ≤ fourthTrace A := sq_nonneg _

end Sketch
end BGT.Gap.Power.Rotations
