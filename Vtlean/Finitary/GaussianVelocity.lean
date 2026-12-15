import Vtlean.Finitary.GaussianScore
import Mathlib.MeasureTheory.Function.L2Space

/-! # Posterior velocities for finite Gaussian interpolation

Weighted Cauchy--Schwarz controls the conditional interpolation velocity by
the actual mean squared displacement of the mixture centres.
-/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- Density-weighted interpolation velocity. -/
noncomputable def gaussianMixtureFlux (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (x : ι → ℝ) (j : ι) : ℝ :=
  ∑ a, w a * coordinateGaussianDensity (u a) x * v a j

/-- Posterior velocity at the observed Gaussian-smoothed point. -/
noncomputable def gaussianMixtureVelocity (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (x : ι → ℝ) (j : ι) : ℝ :=
  gaussianMixtureFlux w u v x j / gaussianMixtureDensity w u x

theorem gaussianMixtureFlux_sq_le (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (x : ι → ℝ) (j : ι) :
    gaussianMixtureFlux w u v x j ^ 2 ≤ gaussianMixtureDensity w u x *
      ∑ a, w a * (coordinateGaussianDensity (u a) x * v a j ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro a _
    exact mul_nonneg (hw a) (coordinateGaussianDensity_pos _ _).le
  · intro a _
    exact mul_nonneg (hw a) (mul_nonneg (coordinateGaussianDensity_pos _ _).le (sq_nonneg _))
  · intro a _
    exact le_of_eq (by ring)

theorem gaussianMixtureVelocity_sq_mul_density_le (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (x : ι → ℝ) (j : ι) :
    gaussianMixtureVelocity w u v x j ^ 2 * gaussianMixtureDensity w u x ≤
      ∑ a, w a * (coordinateGaussianDensity (u a) x * v a j ^ 2) := by
  have hp := gaussianMixtureDensity_pos w u hw hs x
  have heq : gaussianMixtureVelocity w u v x j ^ 2 * gaussianMixtureDensity w u x =
      gaussianMixtureFlux w u v x j ^ 2 / gaussianMixtureDensity w u x := by
    unfold gaussianMixtureVelocity
    field_simp
  rw [heq, div_le_iff₀ hp]
  simpa only [mul_comm] using gaussianMixtureFlux_sq_le w u v hw x j

theorem continuous_gaussianMixtureVelocity (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    Continuous (fun x => gaussianMixtureVelocity w u v x j) := by
  apply Continuous.div _ (continuous_gaussianMixtureDensity w u)
    (fun x => (gaussianMixtureDensity_pos w u hw hs x).ne')
  apply continuous_finsetSum
  intro a _
  exact (continuous_const.mul (continuous_coordinateGaussianDensity (u a))).mul continuous_const

theorem integrable_gaussianMixtureVelocity_sq_mul_density
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    Integrable (fun x => gaussianMixtureVelocity w u v x j ^ 2 * gaussianMixtureDensity w u x) := by
  apply (integrable_finsetSum Finset.univ (fun a _ =>
    ((integrable_coordinateGaussianDensity (u a)).mul_const (v a j ^ 2)).const_mul (w a))).mono'
    (((continuous_gaussianMixtureVelocity w u v hw hs j).pow 2).mul
      (continuous_gaussianMixtureDensity w u)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖gaussianMixtureVelocity w u v x j ^ 2 * gaussianMixtureDensity w u x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
    (gaussianMixtureDensity_pos w u hw hs x).le)]
  exact gaussianMixtureVelocity_sq_mul_density_le w u v hw hs x j

/-- Each posterior velocity coordinate contracts its mean squared displacement. -/
theorem integral_gaussianMixtureVelocity_sq_mul_density_le
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    ∫ x, gaussianMixtureVelocity w u v x j ^ 2 * gaussianMixtureDensity w u x ≤
      ∑ a, w a * v a j ^ 2 := by
  calc
    _ ≤ ∫ x, ∑ a, w a * (coordinateGaussianDensity (u a) x * v a j ^ 2) :=
      integral_mono (integrable_gaussianMixtureVelocity_sq_mul_density w u v hw hs j)
        (integrable_finsetSum Finset.univ (fun a _ =>
          ((integrable_coordinateGaussianDensity (u a)).mul_const (v a j ^ 2)).const_mul (w a)))
        (fun x => gaussianMixtureVelocity_sq_mul_density_le w u v hw hs x j)
    _ = _ := by
      rw [integral_finsetSum _ (fun a _ =>
        ((integrable_coordinateGaussianDensity (u a)).mul_const (v a j ^ 2)).const_mul (w a))]
      simp only [integral_const_mul, integral_mul_const, integral_coordinateGaussianDensity, one_mul]

/-- The total posterior squared velocity is integrable under the smoothed law. -/
theorem integrable_gaussianMixtureVelocity_square (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    Integrable (fun x => ∑ j, gaussianMixtureVelocity w u v x j ^ 2) (gaussianMixtureMeasure w u) := by
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul,
    Finset.mul_sum]
  simpa only [mul_comm] using integrable_finsetSum Finset.univ
    (fun j _ => integrable_gaussianMixtureVelocity_sq_mul_density w u v hw hs j)

/-- The posterior velocity has mean squared norm at most the original displacement. -/
theorem integral_gaussianMixtureVelocity_square_le (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    ∫ x, (∑ j, gaussianMixtureVelocity w u v x j ^ 2) ∂gaussianMixtureMeasure w u ≤
      ∑ a, w a * ∑ j, v a j ^ 2 := by
  rw [integral_gaussianMixtureMeasure w u hw hs]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ =>
    (integrable_gaussianMixtureVelocity_sq_mul_density w u v hw hs j).congr
      (Filter.Eventually.of_forall (fun _ => mul_comm _ _)))]
  calc
    _ ≤ ∑ j, ∑ a, w a * v a j ^ 2 := Finset.sum_le_sum (fun j _ => by
      simpa only [mul_comm] using integral_gaussianMixtureVelocity_sq_mul_density_le w u v hw hs j)
    _ = _ := by rw [Finset.sum_comm]

end Vtlean.Finitary
