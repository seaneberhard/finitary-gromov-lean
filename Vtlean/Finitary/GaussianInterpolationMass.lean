import Vtlean.Finitary.GaussianInterpolation

/-! # Integrability and mass cancellation for Gaussian interpolation derivatives -/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem integrable_gaussianPDFReal_centered (u : ℝ) :
    Integrable (fun x => gaussianPDFReal u 1 x * (x - u)) := by
  have h := ((memLp_id_gaussianReal (μ := u) (v := 1) 1).integrable le_rfl).sub (integrable_const u)
  rw [gaussianReal_of_var_ne_zero u one_ne_zero] at h
  have h' := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF u 1) (Filter.Eventually.of_forall
      (fun _ => gaussianPDF_lt_top))).mp h
  simpa only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, Pi.sub_apply, id_eq] using h'

theorem integral_gaussianPDFReal_centered (u : ℝ) :
    ∫ x, gaussianPDFReal u 1 x * (x - u) = 0 := by
  have h := integral_sub ((memLp_id_gaussianReal (μ := u) (v := 1) 1).integrable le_rfl)
    (integrable_const u)
  simp only [id_eq] at h
  rw [integral_id_gaussianReal, integral_const, probReal_univ, one_smul, sub_self] at h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  simpa only [smul_eq_mul] using h

theorem integrable_coordinateGaussianDensity_centered (u : ι → ℝ) (j : ι) :
    Integrable (fun x => coordinateGaussianDensity u x * (x j - u j)) := by
  classical
  simp_rw [coordinateGaussianDensity_mul_coordinate u _ j (fun y => y - u j)]
  apply Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun i y => gaussianPDFReal (u i) 1 y * (if i = j then y - u j else 1))
  intro i
  by_cases hi : i = j
  · subst i
    simpa using integrable_gaussianPDFReal_centered (u j)
  · simpa [hi] using integrable_gaussianPDFReal (u i) 1

theorem integral_coordinateGaussianDensity_centered (u : ι → ℝ) (j : ι) :
    ∫ x, coordinateGaussianDensity u x * (x j - u j) = 0 := by
  classical
  simp_rw [coordinateGaussianDensity_mul_coordinate u _ j (fun y => y - u j)]
  rw [integral_fintype_prod_volume_eq_prod
    (fun i y => gaussianPDFReal (u i) 1 y * (if i = j then y - u j else 1))]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simpa using integral_gaussianPDFReal_centered (u j)

/-- A spatial flux derivative is integrable; arbitrary signed weights are allowed. -/
theorem integrable_gaussianMixtureFluxDerivative (w : Ω → ℝ) (u v : Ω → ι → ℝ) (j : ι) :
    Integrable (fun x => gaussianMixtureFluxDerivative w u v x j) := by
  unfold gaussianMixtureFluxDerivative
  have h := (integrable_finsetSum Finset.univ (fun a _ =>
    ((integrable_coordinateGaussianDensity_centered (u a) j).const_mul (w a)).mul_const (v a j))).neg
  convert h using 1
  funext x
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Each flux derivative has zero total mass, without an interchange of differentiation and integration. -/
theorem integral_gaussianMixtureFluxDerivative (w : Ω → ℝ) (u v : Ω → ι → ℝ) (j : ι) :
    ∫ x, gaussianMixtureFluxDerivative w u v x j = 0 := by
  have heq : (fun x => gaussianMixtureFluxDerivative w u v x j) =
      fun x => -(∑ a, w a * (coordinateGaussianDensity (u a) x * (x j - u a j)) * v a j) := by
    funext x
    unfold gaussianMixtureFluxDerivative
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [heq, integral_neg, integral_finsetSum _ (fun a _ =>
    ((integrable_coordinateGaussianDensity_centered (u a) j).const_mul (w a)).mul_const (v a j))]
  simp only [integral_mul_const, integral_const_mul, integral_coordinateGaussianDensity_centered,
    mul_zero, zero_mul, Finset.sum_const_zero, neg_zero]

/-- The time derivative constructed in the continuity equation is integrable and has integral zero. -/
theorem gaussianInterpolation_timeDerivative_mass
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (s : ℝ) :
    Integrable (fun x => -∑ j, gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v s) v x j) ∧
    (∫ x, -∑ j, gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v s) v x j) = 0 := by
  have h := integrable_finsetSum Finset.univ (fun j _ =>
    integrable_gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v s) v j)
  refine ⟨h.neg, ?_⟩
  rw [integral_neg, integral_finsetSum _ (fun j _ =>
    integrable_gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v s) v j)]
  simp only [integral_gaussianMixtureFluxDerivative, Finset.sum_const_zero, neg_zero]

end Vtlean.Finitary
