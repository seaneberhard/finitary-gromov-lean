/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StackedSeries

/-! Two independent Gaussian series suffice for the fourth trace estimate. Condition on one standard vector, then use the rectangular series on the other. -/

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

variable {a b c d : ℝ}

theorem affine_avg {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u v : Ω → ℝ} (p : 0 ≤ b) (i : Integrable u μ) (j : Integrable v μ)
    (h : ∀ᵐ x ∂μ, u x ≤ a+b*v x) (l : (∫ x, v x ∂μ) ≤ c) :
    (∫ x, u x ∂μ) ≤ a+b*c := by
  refine (integral_mono_ae i (int_add (integrable_const a) (j.const_mul b)) h).trans ?_
  rw [integral_add (integrable_const _) (j.const_mul b),integral_const_mul]
  simpa using add_le_add (le_refl a) (mul_le_mul_of_nonneg_left l p)

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
theorem series_adj (A : I → X →L[ℝ] X) (h : ∀ i, adjoint (A i) = A i) (g : F) :
    adjoint (seriesAt e A g) = seriesAt e A g := by
  simp only [seriesAt,map_sum,map_smulₛₗ,starRingEnd_apply,star_trivial,h]

def bunch (A : I → I → X →L[ℝ] X) (j : I) :=
  stacked e (fun i => A i j)

def twice (A : I → I → X →L[ℝ] X) (p : F × F) :=
  seriesAt e (fun i => seriesAt e (A i) p.1) p.2

theorem series_inner (A : I → I → X →L[ℝ] X)
    (symm : ∀ i j, adjoint (A i j) = A i j) (g : F) :
    (∫ h, fourthTrace (twice e A (g,h)) ∂stdGaussian F) ≤
      3*fourthTrace (seriesAt e (bunch e A) g) := by
  have z (i) := series_adj e (A i) (symm i) g
  have w := symmetric_four e (fun i => seriesAt e (A i) g) z
  rw [stacked_gram e,stacked_series] at w
  exact w

theorem double_series (A : I → I → X →L[ℝ] X)
    (symm : ∀ i j, adjoint (A i j) = A i j)
    (h : ∀ x, (∑ i, ‖bunch e A i x‖^2) ≤ c*‖x‖^2)
    (k : ∀ y, (∑ i, ‖adjoint (bunch e A i) y‖^2) ≤ d*‖y‖^2)
    {J : F × F → ℝ} (int : Integrable J (twins F)) (p : 0 ≤ b)
    (cost : ∀ g, J g ≤ a+b*fourthTrace (twice e A g)) :
    (∫ g, J g ∂twins F) ≤ a+(b*3)*((c+2*d)*∑ i, ‖vec (bunch e A i)‖^2) := by
  rw [integral_prod _ int]
  refine affine_avg (by positivity) int.integral_prod_left (series_int e (bunch e A)) ?_
    (series_four_le e (bunch e A) h k)
  filter_upwards [int.prod_right_ae] with g ig
  rw [mul_assoc b]
  exact affine_avg p ig (series_int e (fun i => seriesAt e (A i) g))
    (.of_forall fun y => cost (g,y)) (series_inner e A symm g)

end Sketch
end BGT.Gap.Power.Rotations
