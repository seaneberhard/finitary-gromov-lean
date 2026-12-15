import Vtlean.Finitary.GaussianMixture

/-! # The Fisher-information bound for finite Gaussian mixtures

The actual logarithmic coordinate derivatives have mean squared Euclidean
length at most the number of coordinates. A finite weighted Cauchy--Schwarz
argument replaces conditional expectation in this special case.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem hasDerivAt_gaussianPDFReal_unit (u x : ℝ) :
    HasDerivAt (gaussianPDFReal u 1) (-(x - u) * gaussianPDFReal u 1 x) x := by
  have h := (((((hasDerivAt_id x).sub_const u).pow 2).neg).div_const 2).exp.const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1 <;> try rfl
  · funext y
    simp [gaussianPDFReal]
  · simp [gaussianPDFReal]
    ring

theorem coordinateGaussianDensity_update [DecidableEq ι] (u x : ι → ℝ) (j : ι) (y : ℝ) :
    coordinateGaussianDensity u (Function.update x j y) =
      gaussianPDFReal (u j) 1 y * ∏ i ∈ Finset.univ.erase j, gaussianPDFReal (u i) 1 (x i) := by
  unfold coordinateGaussianDensity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

theorem hasDerivAt_coordinateGaussianDensity_update [DecidableEq ι]
    (u x : ι → ℝ) (j : ι) :
    HasDerivAt (fun y => coordinateGaussianDensity u (Function.update x j y))
      (-(x j - u j) * coordinateGaussianDensity u x) (x j) := by
  simp_rw [coordinateGaussianDensity_update]
  have h := (hasDerivAt_gaussianPDFReal_unit (u j) (x j)).mul_const
    (∏ i ∈ Finset.univ.erase j, gaussianPDFReal (u i) 1 (x i))
  convert h using 1 <;> try rfl
  unfold coordinateGaussianDensity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  ring

/-- Unnormalised posterior mean of the Gaussian residual in coordinate `j`. -/
noncomputable def gaussianMixtureResidual (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (x : ι → ℝ) (j : ι) : ℝ :=
  ∑ a, w a * coordinateGaussianDensity (u a) x * (x j - u a j)

/-- The logarithmic coordinate derivative of the mixture density. -/
noncomputable def gaussianMixtureScore (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (x : ι → ℝ) (j : ι) : ℝ :=
  -gaussianMixtureResidual w u x j / gaussianMixtureDensity w u x

theorem hasDerivAt_gaussianMixtureDensity_update [DecidableEq ι]
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (x : ι → ℝ) (j : ι) :
    HasDerivAt (fun y => gaussianMixtureDensity w u (Function.update x j y))
      (-gaussianMixtureResidual w u x j) (x j) := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => (hasDerivAt_coordinateGaussianDensity_update (u a) x j).const_mul (w a))
  convert h using 1 <;> try rfl
  simp only [gaussianMixtureResidual, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem hasDerivAt_log_gaussianMixtureDensity_update [DecidableEq ι]
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (x : ι → ℝ) (j : ι) :
    HasDerivAt (fun y => Real.log (gaussianMixtureDensity w u (Function.update x j y)))
      (gaussianMixtureScore w u x j) (x j) := by
  simpa [gaussianMixtureScore] using (hasDerivAt_gaussianMixtureDensity_update w u x j).log
    (by simpa using (gaussianMixtureDensity_pos w u hw hs x).ne')

theorem gaussianMixtureResidual_sq_le (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (x : ι → ℝ) (j : ι) :
    gaussianMixtureResidual w u x j ^ 2 ≤ gaussianMixtureDensity w u x *
      ∑ a, w a * (coordinateGaussianDensity (u a) x * (x j - u a j) ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro a _
    exact mul_nonneg (hw a) (coordinateGaussianDensity_pos _ _).le
  · intro a _
    exact mul_nonneg (hw a) (mul_nonneg (coordinateGaussianDensity_pos _ _).le (sq_nonneg _))
  · intro a _
    exact le_of_eq (by ring)

theorem gaussianMixtureScore_sq_mul_density_le (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (x : ι → ℝ) (j : ι) :
    gaussianMixtureScore w u x j ^ 2 * gaussianMixtureDensity w u x ≤
      ∑ a, w a * (coordinateGaussianDensity (u a) x * (x j - u a j) ^ 2) := by
  have hp := gaussianMixtureDensity_pos w u hw hs x
  have heq : gaussianMixtureScore w u x j ^ 2 * gaussianMixtureDensity w u x =
      gaussianMixtureResidual w u x j ^ 2 / gaussianMixtureDensity w u x := by
    unfold gaussianMixtureScore
    field_simp
  rw [heq, div_le_iff₀ hp]
  simpa only [mul_comm] using gaussianMixtureResidual_sq_le w u hw x j

theorem continuous_gaussianMixtureScore (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    Continuous (fun x => gaussianMixtureScore w u x j) := by
  apply Continuous.div _ (continuous_gaussianMixtureDensity w u)
    (fun x => (gaussianMixtureDensity_pos w u hw hs x).ne')
  apply Continuous.neg
  apply continuous_finsetSum
  intro a _
  exact (continuous_const.mul (continuous_coordinateGaussianDensity (u a))).mul
    ((continuous_apply j).sub continuous_const)

theorem integrable_gaussianMixtureScore_sq_mul_density (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    Integrable (fun x => gaussianMixtureScore w u x j ^ 2 * gaussianMixtureDensity w u x) := by
  apply (integrable_finsetSum Finset.univ (fun a _ =>
    (integrable_coordinateGaussianDensity_centered_sq (u a) j).const_mul (w a))).mono'
    (((continuous_gaussianMixtureScore w u hw hs j).pow 2).mul
      (continuous_gaussianMixtureDensity w u)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖gaussianMixtureScore w u x j ^ 2 * gaussianMixtureDensity w u x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
    (gaussianMixtureDensity_pos w u hw hs x).le)]
  exact gaussianMixtureScore_sq_mul_density_le w u hw hs x j

/-- Each squared coordinate score has expectation at most one. -/
theorem integral_gaussianMixtureScore_sq_mul_density_le_one
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (j : ι) :
    ∫ x, gaussianMixtureScore w u x j ^ 2 * gaussianMixtureDensity w u x ≤ 1 := by
  calc
    _ ≤ ∫ x, ∑ a, w a * (coordinateGaussianDensity (u a) x * (x j - u a j) ^ 2) :=
      integral_mono (integrable_gaussianMixtureScore_sq_mul_density w u hw hs j)
        (integrable_finsetSum Finset.univ (fun a _ =>
          (integrable_coordinateGaussianDensity_centered_sq (u a) j).const_mul (w a)))
        (fun x => gaussianMixtureScore_sq_mul_density_le w u hw hs x j)
    _ = 1 := by
      rw [integral_finsetSum _ (fun a _ =>
        (integrable_coordinateGaussianDensity_centered_sq (u a) j).const_mul (w a))]
      simp [integral_const_mul, integral_coordinateGaussianDensity_centered_sq, hs]

/-- The total Fisher information of any finite mixture of translates of a
standard Gaussian is at most the dimension, uniformly in centres and weights. -/
theorem integral_gaussianMixtureScore_sq_mul_density_le_card
    (w : Ω → ℝ) (u : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    ∫ x, (∑ j, gaussianMixtureScore w u x j ^ 2) * gaussianMixtureDensity w u x ≤
      Fintype.card ι := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => integrable_gaussianMixtureScore_sq_mul_density w u hw hs j)]
  calc
    _ ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum
      (fun j _ => integral_gaussianMixtureScore_sq_mul_density_le_one w u hw hs j)
    _ = Fintype.card ι := by simp

/-- The squared Euclidean score is integrable for the mixture probability measure. -/
theorem integrable_gaussianMixtureScore_square (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    Integrable (fun x => ∑ j, gaussianMixtureScore w u x j ^ 2) (gaussianMixtureMeasure w u) := by
  rw [gaussianMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul,
    Finset.mul_sum]
  simpa only [mul_comm] using integrable_finsetSum Finset.univ
    (fun j _ => integrable_gaussianMixtureScore_sq_mul_density w u hw hs j)

/-- Probability-measure form of the dimension bound for Gaussian smoothing. -/
theorem integral_gaussianMixtureScore_square_le_card (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    ∫ x, (∑ j, gaussianMixtureScore w u x j ^ 2) ∂gaussianMixtureMeasure w u ≤
      Fintype.card ι := by
  rw [integral_gaussianMixtureMeasure w u hw hs]
  simpa only [mul_comm] using integral_gaussianMixtureScore_sq_mul_density_le_card w u hw hs

end Vtlean.Finitary
