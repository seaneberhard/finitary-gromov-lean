import Vtlean.Finitary.GaussianMoments
import Vtlean.Finitary.GaussianPMFContinuity

/-! # Conditional Gaussian information for actual finite PMF branches

Branch sample supports may differ. The mixture identity is stated directly
for the already constructed densities, so no common indexing support is needed.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {α β ι B : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype ι] [Fintype B]

theorem integrable_finitePMFGaussianDensity_mul_log_other
    (p : PMF α) (hp : p.support.Finite) (u : α → ι → ℝ)
    (q : PMF β) (hq : q.support.Finite) (z : β → ι → ℝ) :
    Integrable (fun x => finitePMFGaussianDensity p hp u x *
      Real.log (finitePMFGaussianDensity q hq z x)) :=
  integrable_gaussianMixtureDensity_mul_log_mixture _ _ (fun _ => ENNReal.toReal_nonneg)
    (finitePMF_support_weights_sum p hp) _ _ (fun _ => ENNReal.toReal_nonneg)
    (finitePMF_support_weights_sum q hq)

theorem finitePMFGaussian_klDiv_toReal_eq_crossEntropy_sub
    (p : PMF α) (hp : p.support.Finite) (u : α → ι → ℝ)
    (q : PMF β) (hq : q.support.Finite) (z : β → ι → ℝ) :
    (InformationTheory.klDiv (finitePMFGaussianMeasure p hp u)
      (finitePMFGaussianMeasure q hq z)).toReal =
      -(∫ x, finitePMFGaussianDensity p hp u x * Real.log (finitePMFGaussianDensity q hq z x)) -
        finitePMFGaussianEntropy p hp u := by
  unfold finitePMFGaussianMeasure
  rw [← gaussianMixtureRelativeEntropy_eq_klDiv_toReal _ _
    (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum p hp) _ _
    (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum q hq)]
  exact gaussianMixtureRelativeEntropy_eq_crossEntropy_sub _ _
    (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum p hp) _ _
    (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum q hq)

/-- Weighted average of the genuine finite measure KL divergences. -/
noncomputable def finitePMFGaussianInformation (r : B → ℝ) (p : B → PMF α)
    (hp : ∀ s, (p s).support.Finite) (u : B → α → ι → ℝ)
    (q : PMF β) (hq : q.support.Finite) (z : β → ι → ℝ) : ℝ :=
  ∑ s, r s * (InformationTheory.klDiv (finitePMFGaussianMeasure (p s) (hp s) (u s))
    (finitePMFGaussianMeasure q hq z)).toReal

omit [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem finitePMFGaussianInformation_nonneg (r : B → ℝ) (hr : ∀ s, 0 ≤ r s)
    (p : B → PMF α) (hp : ∀ s, (p s).support.Finite) (u : B → α → ι → ℝ)
    (q : PMF β) (hq : q.support.Finite) (z : β → ι → ℝ) :
    0 ≤ finitePMFGaussianInformation r p hp u q hq z := by
  exact Finset.sum_nonneg (fun s _ => mul_nonneg (hr s) ENNReal.toReal_nonneg)

/-- The exact density mixture identity yields the actual entropy difference,
even when each branch has a different finite support. -/
theorem finitePMFGaussianInformation_eq_entropy_sub
    (r : B → ℝ) (p : B → PMF α) (hp : ∀ s, (p s).support.Finite) (u : B → α → ι → ℝ)
    (q : PMF β) (hq : q.support.Finite) (z : β → ι → ℝ)
    (hmix : ∀ x, finitePMFGaussianDensity q hq z x =
      ∑ s, r s * finitePMFGaussianDensity (p s) (hp s) (u s) x) :
    finitePMFGaussianInformation r p hp u q hq z =
      finitePMFGaussianEntropy q hq z - ∑ s, r s * finitePMFGaussianEntropy (p s) (hp s) (u s) := by
  have hcross (s) := integrable_finitePMFGaussianDensity_mul_log_other (p s) (hp s) (u s) q hq z
  have heq : (∑ s, r s * ∫ x, finitePMFGaussianDensity (p s) (hp s) (u s) x *
      Real.log (finitePMFGaussianDensity q hq z x)) =
      ∫ x, finitePMFGaussianDensity q hq z x * Real.log (finitePMFGaussianDensity q hq z x) := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun s _ => (hcross s).const_mul (r s))]
    congr 1
    funext x
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← hmix]
  unfold finitePMFGaussianInformation
  simp_rw [finitePMFGaussian_klDiv_toReal_eq_crossEntropy_sub, mul_sub, mul_neg]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, heq]
  rfl

/-- Actual PMF coupling budgets give a transport-error entropy estimate.
The proxy branch entropy remains explicit until an isometry is proved. -/
theorem finitePMFGaussianInformation_transport_entropy
    (r : B → ℝ) (hr : ∀ s, 0 ≤ r s) (p : B → PMF α)
    (hp : ∀ s, (p s).support.Finite) (u v : B → α → ι → ℝ)
    (q : PMF β) (hq : q.support.Finite) (z : β → ι → ℝ)
    (hmix : ∀ x, finitePMFGaussianDensity q hq z x =
      ∑ s, r s * finitePMFGaussianDensity (p s) (hp s) (u s) x) :
    finitePMFGaussianEntropy q hq z - ∑ s, r s * finitePMFGaussianEntropy (p s) (hp s) (v s) ≥
      finitePMFGaussianInformation r p hp u q hq z -
      Real.sqrt (Fintype.card ι) * ∑ s, r s *
        Real.sqrt (∫ a, ∑ j, (v s a j - u s a j) ^ 2 ∂(p s).toMeasure) := by
  have hb (s) : finitePMFGaussianEntropy (p s) (hp s) (v s) -
      Real.sqrt (Fintype.card ι) *
        Real.sqrt (∫ a, ∑ j, (v s a j - u s a j) ^ 2 ∂(p s).toMeasure) ≤
      finitePMFGaussianEntropy (p s) (hp s) (u s) := by
    have h := (le_abs_self _).trans
      (abs_finitePMFGaussianEntropy_sub_le (p s) (hp s) (u s) (v s))
    nlinarith
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => mul_le_mul_of_nonneg_left (hb s) (hr s))
  simp_rw [mul_sub, Finset.sum_sub_distrib] at h
  have heq : (∑ s, r s * (Real.sqrt (Fintype.card ι) *
      Real.sqrt (∫ a, ∑ j, (v s a j - u s a j) ^ 2 ∂(p s).toMeasure))) =
      Real.sqrt (Fintype.card ι) * ∑ s, r s *
        Real.sqrt (∫ a, ∑ j, (v s a j - u s a j) ^ 2 ∂(p s).toMeasure) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [heq] at h
  rw [finitePMFGaussianInformation_eq_entropy_sub r p hp u q hq z hmix]
  linarith

end Vtlean.Finitary
