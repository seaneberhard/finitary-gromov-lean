import Vtlean.Finitary.GaussianPairing
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The finite Gaussian interpolation continuity equation

This module proves actual time and coordinate derivatives of the density
and flux. It does not exchange entropy differentiation with integration.
-/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- Affine motion of mixture centres with their specified displacements. -/
def gaussianInterpolationCentres (u v : Ω → ι → ℝ) (s : ℝ) : Ω → ι → ℝ :=
  fun a j => u a j + s * v a j

/-- Time derivative of a single Gaussian factor when its mean moves affinely. -/
theorem hasDerivAt_gaussianPDFReal_affine_mean (u v x s : ℝ) :
    HasDerivAt (fun t => gaussianPDFReal (u + t * v) 1 x)
      (v * (x - (u + s * v)) * gaussianPDFReal (u + s * v) 1 x) s := by
  have h := (((((hasDerivAt_const s x).sub
    ((hasDerivAt_id s).mul_const v |>.const_add u)).pow 2).neg).div_const 2).exp.const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1 <;> try rfl
  · funext t
    simp [gaussianPDFReal]
  · simp [gaussianPDFReal]
    ring

/-- Time derivative of an actual product Gaussian with a moving mean. -/
theorem hasDerivAt_coordinateGaussianDensity_affine_mean
    (u v x : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t => coordinateGaussianDensity (fun j => u j + t * v j) x)
      (∑ j, v j * (x j - (u j + s * v j)) *
        coordinateGaussianDensity (fun j => u j + s * v j) x) s := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun j _ => hasDerivAt_gaussianPDFReal_affine_mean (u j) (v j) (x j) s)
  convert h using 1 <;> try rfl
  simp only [smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold coordinateGaussianDensity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  ring

/-- Explicit coordinate derivative of the Gaussian flux. -/
noncomputable def gaussianMixtureFluxDerivative (w : Ω → ℝ) (u v : Ω → ι → ℝ)
    (x : ι → ℝ) (j : ι) : ℝ :=
  -∑ a, w a * coordinateGaussianDensity (u a) x * v a j * (x j - u a j)

/-- The explicit flux derivative is its actual spatial coordinate derivative. -/
theorem hasDerivAt_gaussianMixtureFlux_update [DecidableEq ι]
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (x : ι → ℝ) (j : ι) :
    HasDerivAt (fun y => gaussianMixtureFlux w u v (Function.update x j y) j)
      (gaussianMixtureFluxDerivative w u v x j) (x j) := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => ((hasDerivAt_coordinateGaussianDensity_update (u a) x j).const_mul (w a)).mul_const (v a j))
  convert h using 1 <;> try rfl
  simp only [gaussianMixtureFluxDerivative, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Pointwise continuity equation for the actual interpolated mixture density. -/
theorem hasDerivAt_gaussianMixtureDensity_interpolation
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (x : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t => gaussianMixtureDensity w (gaussianInterpolationCentres u v t) x)
      (-∑ j, gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v s) v x j) s := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => (hasDerivAt_coordinateGaussianDensity_affine_mean (u a) (v a) x s).const_mul (w a))
  convert h using 1 <;> try rfl
  simp only [gaussianMixtureFluxDerivative, gaussianInterpolationCentres, ← Finset.sum_neg_distrib,
    neg_neg, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  change w j * coordinateGaussianDensity (fun i => u j i + s * v j i) x * v j a *
    (x a - (u j a + s * v j a)) = _
  ring

/-- Actual pointwise derivative of the differential entropy integrand. -/
theorem hasDerivAt_gaussianMixtureEntropy_integrand_interpolation
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (x : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun t => gaussianMixtureDensity w (gaussianInterpolationCentres u v t) x *
      Real.log (gaussianMixtureDensity w (gaussianInterpolationCentres u v t) x))
      ((Real.log (gaussianMixtureDensity w (gaussianInterpolationCentres u v s) x) + 1) *
        (-∑ j, gaussianMixtureFluxDerivative w (gaussianInterpolationCentres u v s) v x j)) s := by
  exact (Real.hasDerivAt_mul_log
    (gaussianMixtureDensity_pos w (gaussianInterpolationCentres u v s) hw hs x).ne').comp s
      (hasDerivAt_gaussianMixtureDensity_interpolation w u v x s)

/-- The proved pairing bound is uniform along the actual affine interpolation. -/
theorem gaussianInterpolation_flux_score_integrable_and_bound
    (w : Ω → ℝ) (u v : Ω → ι → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (s : ℝ) :
    Integrable (fun x => |∑ j, gaussianMixtureFlux w (gaussianInterpolationCentres u v s) v x j *
      gaussianMixtureScore w (gaussianInterpolationCentres u v s) x j|) ∧
    (∫ x, |∑ j, gaussianMixtureFlux w (gaussianInterpolationCentres u v s) v x j *
      gaussianMixtureScore w (gaussianInterpolationCentres u v s) x j|) ≤
        Real.sqrt (∑ a, w a * ∑ j, v a j ^ 2) * Real.sqrt (Fintype.card ι) :=
  ⟨integrable_abs_gaussianMixtureFlux_score w (gaussianInterpolationCentres u v s) v hw hs,
    integral_abs_gaussianMixtureFlux_score_le w (gaussianInterpolationCentres u v s) v hw hs⟩

end Vtlean.Finitary
