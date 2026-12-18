/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FourthRemainder

/-! Symmetrization preserves the mean and second coefficients. The dimension-free correlation estimate can therefore be used without any parity assumption on the original field. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a b r s : ℝ} {G H J : F → E}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

variable [FiniteDimensional ℝ E]

def evenField (H : F → E) (x : F) := (1/2:ℝ) • (H x+H (-x))

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
  [InnerProductSpace ℝ F] in
theorem evenField_cont (c : Continuous H) : Continuous (evenField H) := by
  unfold evenField
  fun_prop

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
  [InnerProductSpace ℝ F] in
theorem evenField_bound (w : ∀ g, ‖H g‖ ≤ 1) (g : F) : ‖evenField H g‖ ≤ 1 := by
  rw [evenField,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [norm_add_le (H g) (H (-g)),w g,w (-g)]

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
  [InnerProductSpace ℝ F] in
theorem evenField_neg (H : F → E) (g : F) : evenField H (-g) = evenField H g := by
  rw [evenField,neg_neg,add_comm,evenField]

omit [FiniteDimensional ℝ E] in
theorem evenField_mean (m : Integrable H (stdGaussian F)) :
    gaussMean (evenField H) = gaussMean H := by
  have n : Integrable (fun x => H (-x)) (stdGaussian F) :=
    pull_int (rotate_gaussian (LinearIsometryEquiv.neg ℝ)) m
  unfold evenField gaussMean
  rw [integral_smul,integral_add m n,negate_average,← two_smul ℝ,smul_smul]
  norm_num

omit [FiniteDimensional ℝ E] in
theorem evenField_array (p : PairInt H) :
    secondArray e (evenField H) = secondArray e H := by
  funext i j
  have h (x : F) : centeredPair (e i) (e j) (-x) = centeredPair (e i) (e j) x := by
    simp only [centeredPair,twoCoord,inner_neg_right,neg_mul_neg]
  refine Eq.trans ?_ (evenField_mean (p (e i) (e j)))
  unfold secondArray coefficient gaussMean
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [evenField,h,smul_add,smul_comm _ (1/2:ℝ)]

theorem evenField_corr (c : Continuous H) (w : ∀ x, ‖H x‖ ≤ 1)
    (u : r^2+a^2 = 1) (p : 0 ≤ a) :
    gaussCorr (offMean (evenField H)) (offMean (evenField H)) r a ≤
      r^4+(r^2/2)*arraySq (secondArray e H) := by
  rw [← evenField_array e (.bounded c w)]
  exact even_corr e (evenField_cont c) (evenField_bound w) (evenField_neg _) u p

end Sketch
end BGT.Gap.Power.Rotations
