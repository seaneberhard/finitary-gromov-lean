import Vtlean.Finitary.PositiveResolvent

/-!
# Trace pairings with a resolvent that need not have finite rank

Finite rank of the right factor is sufficient. This is essential when pairing
the energy operator with the bounded inverse of `J + θI` on an infinite space.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Composition with a finite-rank right factor still has finite rank. -/
theorem finiteDimensional_range_mul_right (A B : E →L[ℝ] E)
    (hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap)) :
    FiniteDimensional ℝ (LinearMap.range (A * B).toLinearMap) := by
  let W := (LinearMap.range B.toLinearMap).map A.toLinearMap
  have hr : LinearMap.range (A * B).toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact ⟨B x, ⟨x, rfl⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hr

variable [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Trace pairing with a second moment needs no finite-rank assumption on the left factor. -/
theorem finiteRankTrace_mul_secondMoment_general (A : E →L[ℝ] E)
    (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    finiteRankTrace (A * pmfSecondMoment p f) = ∫ x, ⟪f x, A (f x)⟫_ℝ ∂p.toMeasure := by
  rw [pmfSecondMoment_eq_sum p hp, Finset.mul_sum]
  simp_rw [mul_smul_comm]
  rw [finiteRankTrace_sum _ _ (fun x _ => finiteDimensional_range_smul _
    (finiteDimensional_range_mul_right _ _ (rankOne_finiteDimensional_range _ _)) _)]
  simp_rw [finiteRankTrace_smul _
    (finiteDimensional_range_mul_right _ _ (rankOne_finiteDimensional_range _ _)),
    finiteRankTrace_mul_rankOne]
  exact (PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp) _).symm

/-- The actual resolvent/second-moment trace is nonnegative. -/
theorem resolvent_secondMoment_trace_nonneg (A : E →L[ℝ] E) (hA : A.IsPositive)
    {θ : ℝ} (hθ : 0 < θ) (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    0 ≤ finiteRankTrace (positiveResolvent A θ * pmfSecondMoment p f) := by
  rw [finiteRankTrace_mul_secondMoment_general _ p hp]
  exact integral_nonneg (fun x => (positiveResolvent_positive A hA hθ).inner_nonneg_right _)

/-- The inverse operator-norm bound controls the actual resolvent trace pairing. -/
theorem resolvent_secondMoment_trace_le (A : E →L[ℝ] E) (hA : A.IsPositive)
    {θ : ℝ} (hθ : 0 < θ) (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    finiteRankTrace (positiveResolvent A θ * pmfSecondMoment p f) ≤
      θ⁻¹ * ∫ x, ‖f x‖ ^ 2 ∂p.toMeasure := by
  rw [finiteRankTrace_mul_secondMoment_general _ p hp]
  calc (∫ x, ⟪f x, positiveResolvent A θ (f x)⟫_ℝ ∂p.toMeasure)
      ≤ ∫ x, θ⁻¹ * ‖f x‖ ^ 2 ∂p.toMeasure := by
        apply integral_mono (PMF.integrable_of_finite_support hp _)
          (PMF.integrable_of_finite_support hp _)
        intro x
        simpa only [real_inner_comm] using positiveResolvent_inner_le A hA hθ (f x)
    _ = _ := integral_const_mul _ _

/-- Splitting a vector into a branch mean and a defect gives the trace estimate
needed for effective rank, with the defect controlled by `1/θ`. -/
theorem resolvent_secondMoment_add_trace_le (A : E →L[ℝ] E) (hA : A.IsPositive)
    {θ : ℝ} (hθ : 0 < θ) (p : PMF Ω) (hp : p.support.Finite) (c d : Ω → E) :
    finiteRankTrace (positiveResolvent A θ * pmfSecondMoment p (fun x => c x + d x)) ≤
      2 * (∫ x, ⟪positiveResolvent A θ (c x), c x⟫_ℝ ∂p.toMeasure) +
        2 * θ⁻¹ * (∫ x, ‖d x‖ ^ 2 ∂p.toMeasure) := by
  rw [finiteRankTrace_mul_secondMoment_general _ p hp]
  calc (∫ x, ⟪c x + d x, positiveResolvent A θ (c x + d x)⟫_ℝ ∂p.toMeasure)
      ≤ ∫ x, 2 * ⟪positiveResolvent A θ (c x), c x⟫_ℝ + 2 * θ⁻¹ * ‖d x‖ ^ 2 ∂p.toMeasure := by
        apply integral_mono (PMF.integrable_of_finite_support hp _)
          (PMF.integrable_of_finite_support hp _)
        intro x
        have h := positive_inner_add_le _ (positiveResolvent_positive A hA hθ) (c x) (d x)
        have hd := positiveResolvent_inner_le A hA hθ (d x)
        dsimp only
        rw [real_inner_comm]
        linarith
    _ = _ := by
      rw [integral_add (PMF.integrable_of_finite_support hp _) (PMF.integrable_of_finite_support hp _)]
      rw [integral_const_mul, integral_const_mul]

end Vtlean.Finitary
