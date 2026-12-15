import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Finite mixtures of unit-covariance Gaussian densities

Coordinate products use product Lebesgue measure. Squared Euclidean lengths
are written as sums of coordinate squares, independently of the Pi sup norm.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- Unit-covariance Gaussian density with centre `u`, in finite coordinates. -/
noncomputable def coordinateGaussianDensity (u x : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (u i) 1 (x i)

theorem coordinateGaussianDensity_pos (u x : ι → ℝ) :
    0 < coordinateGaussianDensity u x :=
  Finset.prod_pos (fun _i _ => gaussianPDFReal_pos _ _ _ one_ne_zero)

theorem continuous_coordinateGaussianDensity (u : ι → ℝ) :
    Continuous (coordinateGaussianDensity u) := by
  unfold coordinateGaussianDensity gaussianPDFReal
  fun_prop

theorem integrable_coordinateGaussianDensity (u : ι → ℝ) :
    Integrable (coordinateGaussianDensity u) :=
  Integrable.fintype_prod (fun i => integrable_gaussianPDFReal (u i) 1)

theorem integral_coordinateGaussianDensity (u : ι → ℝ) :
    ∫ x, coordinateGaussianDensity u x = 1 := by
  unfold coordinateGaussianDensity
  rw [integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one _ one_ne_zero]

/-- Multiplication by a function of one coordinate stays a product. -/
theorem coordinateGaussianDensity_mul_coordinate [DecidableEq ι]
    (u x : ι → ℝ) (j : ι) (f : ℝ → ℝ) :
    coordinateGaussianDensity u x * f (x j) =
      ∏ i, gaussianPDFReal (u i) 1 (x i) * (if i = j then f (x i) else 1) := by
  rw [Finset.prod_mul_distrib]
  simp [coordinateGaussianDensity]

theorem integrable_gaussianPDFReal_centered_sq (u : ℝ) :
    Integrable (fun x => gaussianPDFReal u 1 x * (x - u) ^ 2) := by
  have h := ((memLp_id_gaussianReal (μ := u) (v := 1) 2).sub (memLp_const u)).integrable_sq
  rw [gaussianReal_of_var_ne_zero u one_ne_zero] at h
  have h' := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF u 1) (Filter.Eventually.of_forall
      (fun _ => gaussianPDF_lt_top))).mp h
  simpa using h'

theorem integral_gaussianPDFReal_centered_sq (u : ℝ) :
    ∫ x, gaussianPDFReal u 1 x * (x - u) ^ 2 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := u) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  change (∫ x, (x - ∫ y, y ∂gaussianReal u 1) ^ 2 ∂gaussianReal u 1) = (1 : ℝ) at h
  rw [integral_id_gaussianReal] at h
  simpa only [integral_gaussianReal_eq_integral_smul one_ne_zero,
    smul_eq_mul, NNReal.coe_one] using h

theorem integrable_coordinateGaussianDensity_centered_sq (u : ι → ℝ) (j : ι) :
    Integrable (fun x => coordinateGaussianDensity u x * (x j - u j) ^ 2) := by
  classical
  simp_rw [coordinateGaussianDensity_mul_coordinate u _ j (fun y => (y - u j) ^ 2)]
  apply Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun i y => gaussianPDFReal (u i) 1 y * (if i = j then (y - u j) ^ 2 else 1))
  intro i
  by_cases hi : i = j
  · subst i
    simpa using integrable_gaussianPDFReal_centered_sq (u j)
  · simpa [hi] using integrable_gaussianPDFReal (u i) 1

theorem integral_coordinateGaussianDensity_centered_sq (u : ι → ℝ) (j : ι) :
    ∫ x, coordinateGaussianDensity u x * (x j - u j) ^ 2 = 1 := by
  classical
  simp_rw [coordinateGaussianDensity_mul_coordinate u _ j (fun y => (y - u j) ^ 2)]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i y => gaussianPDFReal (u i) 1 y * (if i = j then (y - u j) ^ 2 else 1))]
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : i = j
  · subst i
    simpa using integral_gaussianPDFReal_centered_sq (u j)
  · simpa [hi] using integral_gaussianPDFReal_eq_one (u i) one_ne_zero

/-- Finite Gaussian smoothing, allowing zero weights. Probability hypotheses
are imposed on the theorems, not hidden in the definition. -/
noncomputable def gaussianMixtureDensity (w : Ω → ℝ) (u : Ω → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ a, w a * coordinateGaussianDensity (u a) x

theorem continuous_gaussianMixtureDensity (w : Ω → ℝ) (u : Ω → ι → ℝ) :
    Continuous (gaussianMixtureDensity w u) := by
  apply continuous_finsetSum
  intro a _
  exact continuous_const.mul (continuous_coordinateGaussianDensity (u a))

theorem integrable_gaussianMixtureDensity (w : Ω → ℝ) (u : Ω → ι → ℝ) :
    Integrable (gaussianMixtureDensity w u) :=
  integrable_finsetSum _ (fun a _ => (integrable_coordinateGaussianDensity (u a)).const_mul _)

theorem integral_gaussianMixtureDensity (w : Ω → ℝ) (u : Ω → ι → ℝ) :
    ∫ x, gaussianMixtureDensity w u x = ∑ a, w a := by
  unfold gaussianMixtureDensity
  rw [integral_finsetSum _ (fun a _ => (integrable_coordinateGaussianDensity (u a)).const_mul _)]
  simp [integral_const_mul, integral_coordinateGaussianDensity]

theorem gaussianMixtureDensity_pos (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (x : ι → ℝ) :
    0 < gaussianMixtureDensity w u x := by
  have hex : ∃ a, 0 < w a := by
    by_contra! h
    have hz : ∑ a, w a = 0 := Finset.sum_eq_zero (fun a _ => le_antisymm (h a) (hw a))
    linarith
  obtain ⟨a, ha⟩ := hex
  apply Finset.sum_pos'
  · intro b _
    exact mul_nonneg (hw b) (coordinateGaussianDensity_pos _ _).le
  · exact ⟨a, Finset.mem_univ a, mul_pos ha (coordinateGaussianDensity_pos _ _)⟩

/-- The measure associated to the explicit finite Gaussian mixture density. -/
noncomputable def gaussianMixtureMeasure (w : Ω → ℝ) (u : Ω → ι → ℝ) : Measure (ι → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (gaussianMixtureDensity w u x))

theorem isProbabilityMeasure_gaussianMixtureMeasure (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    IsProbabilityMeasure (gaussianMixtureMeasure w u) := by
  constructor
  rw [gaussianMixtureMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_gaussianMixtureDensity w u)
      (Filter.Eventually.of_forall (fun x => (gaussianMixtureDensity_pos w u hw hs x).le)),
    integral_gaussianMixtureDensity, hs, ENNReal.ofReal_one]

theorem integral_gaussianMixtureMeasure (w : Ω → ℝ) (u : Ω → ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (f : (ι → ℝ) → ℝ) :
    ∫ x, f x ∂gaussianMixtureMeasure w u = ∫ x, gaussianMixtureDensity w u x * f x := by
  rw [gaussianMixtureMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_gaussianMixtureDensity w u).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gaussianMixtureDensity_pos w u hw hs _).le, smul_eq_mul]

end Vtlean.Finitary
