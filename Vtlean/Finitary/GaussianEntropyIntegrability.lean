import Vtlean.Finitary.GaussianLogMoments

/-! # Integrability prerequisites for Gaussian entropy integration by parts -/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem memLp_gaussianMixtureVelocity_coordinate (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    MemLp (fun x => gaussianMixtureVelocity w u v x j) 2 (gaussianMixtureMeasure w u) := by
  apply (memLp_two_iff_integrable_sq
    (continuous_gaussianMixtureVelocity w u v hw hs j).aestronglyMeasurable).mpr
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul,
    mul_comm] using integrable_gaussianMixtureVelocity_sq_mul_density w u v hw hs j

/-- The flux times the log density is integrable. -/
theorem integrable_gaussianMixtureFlux_mul_log (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    Integrable (fun x => gaussianMixtureFlux w u v x j * Real.log (gaussianMixtureDensity w u x)) := by
  have h := (memLp_gaussianMixtureVelocity_coordinate w u v hw hs j).integrable_mul
    (memLp_log_gaussianMixtureDensity w u hw hs)
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simp only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul] at h
  apply h.congr
  apply Filter.Eventually.of_forall
  intro x
  change gaussianMixtureDensity w u x * (gaussianMixtureVelocity w u v x j *
    Real.log (gaussianMixtureDensity w u x)) = _
  rw [← mul_assoc, gaussianMixtureDensity_mul_velocity w u v hw hs]

/-- Weighted contraction for a normalized flux derivative. -/
theorem gaussianMixtureFluxDerivative_sq_mul_density_le
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (x : ι → ℝ) (j : ι) :
    (gaussianMixtureFluxDerivative w u v x j / gaussianMixtureDensity w u x) ^ 2 *
      gaussianMixtureDensity w u x ≤
        ∑ a, w a * (coordinateGaussianDensity (u a) x * (v a j * (x j - u a j)) ^ 2) := by
  have hc : gaussianMixtureFluxDerivative w u v x j ^ 2 ≤ gaussianMixtureDensity w u x *
      ∑ a, w a * (coordinateGaussianDensity (u a) x * (v a j * (x j - u a j)) ^ 2) := by
    unfold gaussianMixtureFluxDerivative
    rw [neg_sq]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro a _
      exact mul_nonneg (hw a) (coordinateGaussianDensity_pos _ _).le
    · intro a _
      exact mul_nonneg (hw a) (mul_nonneg (coordinateGaussianDensity_pos _ _).le (sq_nonneg _))
    · intro a _
      exact le_of_eq (by ring)
  have heq : (gaussianMixtureFluxDerivative w u v x j / gaussianMixtureDensity w u x) ^ 2 *
      gaussianMixtureDensity w u x = gaussianMixtureFluxDerivative w u v x j ^ 2 /
        gaussianMixtureDensity w u x := by field_simp
  rw [heq, div_le_iff₀ (gaussianMixtureDensity_pos w u hw hs x)]
  simpa only [mul_comm] using hc

/-- The flux derivative divided by density lies in L² under the actual law. -/
theorem memLp_gaussianMixtureFluxDerivative_div_density
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    MemLp (fun x => gaussianMixtureFluxDerivative w u v x j / gaussianMixtureDensity w u x)
      2 (gaussianMixtureMeasure w u) := by
  have hd : Continuous (fun x => gaussianMixtureFluxDerivative w u v x j) := by
    unfold gaussianMixtureFluxDerivative
    apply Continuous.neg
    apply continuous_finsetSum
    intro a _
    have hc := continuous_coordinateGaussianDensity (u a)
    fun_prop
  have hq := hd.div (continuous_gaussianMixtureDensity w u)
    (fun x => (gaussianMixtureDensity_pos w u hw hs x).ne')
  apply (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mpr
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul]
  have hb : Integrable (fun x => ∑ a, w a * (coordinateGaussianDensity (u a) x *
      (v a j * (x j - u a j)) ^ 2)) := by
    apply integrable_finsetSum Finset.univ
    intro a _
    convert ((integrable_coordinateGaussianDensity_centered_sq (u a) j).mul_const
      (v a j ^ 2)).const_mul (w a) using 1 <;> try rfl
    funext x
    ring
  apply hb.mono' ((continuous_gaussianMixtureDensity w u).mul (hq.pow 2)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖gaussianMixtureDensity w u x *
    (gaussianMixtureFluxDerivative w u v x j / gaussianMixtureDensity w u x) ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussianMixtureDensity_pos w u hw hs x).le (sq_nonneg _))]
  simpa only [mul_comm] using gaussianMixtureFluxDerivative_sq_mul_density_le w u v hw hs x j

/-- The spatial flux derivative times the log density is integrable. -/
theorem integrable_gaussianMixtureFluxDerivative_mul_log
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    Integrable (fun x => gaussianMixtureFluxDerivative w u v x j *
      Real.log (gaussianMixtureDensity w u x)) := by
  have h := (memLp_gaussianMixtureFluxDerivative_div_density w u v hw hs j).integrable_mul
    (memLp_log_gaussianMixtureDensity w u hw hs)
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  simp only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul] at h
  apply h.congr
  apply Filter.Eventually.of_forall
  intro x
  change gaussianMixtureDensity w u x * ((gaussianMixtureFluxDerivative w u v x j /
    gaussianMixtureDensity w u x) * Real.log (gaussianMixtureDensity w u x)) = _
  rw [← mul_assoc, mul_div_cancel₀ _ (gaussianMixtureDensity_pos w u hw hs x).ne']

/-- For every interpolation time, the pointwise entropy-integrand derivative
constructed previously is genuinely integrable in space. -/
theorem integrable_gaussianInterpolation_entropyIntegrand_derivative
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (s : ℝ) :
    Integrable (fun x => (Real.log (gaussianMixtureDensity w (gaussianInterpolationCentres u v s) x) + 1) *
      (-∑ j, gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v s) v x j)) := by
  have h := (integrable_finsetSum Finset.univ (fun j _ =>
    integrable_gaussianMixtureFluxDerivative_mul_log w (gaussianInterpolationCentres u v s) v hw hs j)).neg
  have hm := (gaussianInterpolation_timeDerivative_mass w u v s).1
  convert h.add hm using 1 <;> try rfl
  funext x
  simp only [Pi.add_apply, Pi.neg_apply]
  rw [add_mul, one_mul, mul_neg, Finset.mul_sum]
  simp only [mul_comm]

end Vtlean.Finitary
