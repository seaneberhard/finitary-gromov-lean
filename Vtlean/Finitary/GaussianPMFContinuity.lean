import Vtlean.Finitary.GaussianEntropyContinuity
import Vtlean.Finitary.GaussianVolume

/-! # Gaussian entropy continuity for actual finite PMF and Hilbert-space laws -/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {α ι : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]

/-- The displacement budget is the expectation under the actual finite PMF. -/
theorem abs_finitePMFGaussianEntropy_sub_le
    (p : PMF α) (hp : p.support.Finite) (u z : α → ι → ℝ) :
    |finitePMFGaussianEntropy p hp z - finitePMFGaussianEntropy p hp u| ≤
      Real.sqrt (∫ a, ∑ j, (z a j - u a j) ^ 2 ∂p.toMeasure) * Real.sqrt (Fintype.card ι) := by
  classical
  have h := abs_gaussianMixtureEntropy_sub_le
    (fun a : hp.toFinset => (p a.val).toReal) (fun a => u a.val) (fun a => z a.val)
    (fun _ => ENNReal.toReal_nonneg) (finitePMF_support_weights_sum p hp)
  rw [Finset.sum_coe_sort hp.toFinset (fun a => (p a).toReal * ∑ j, (z a j - u a j) ^ 2)] at h
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  simpa only [smul_eq_mul, finitePMFGaussianEntropy] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In orthonormal coordinates the bound uses intrinsic squared displacement. -/
theorem abs_finitePMFGaussianEntropy_orthonormal_sub_le
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite) (u z : α → E) :
    |finitePMFGaussianEntropy p hp (fun a j => b.repr (z a) j) -
      finitePMFGaussianEntropy p hp (fun a j => b.repr (u a) j)| ≤
        Real.sqrt (∫ a, ‖z a - u a‖ ^ 2 ∂p.toMeasure) * Real.sqrt (Fintype.card ι) := by
  have h := abs_finitePMFGaussianEntropy_sub_le p hp
    (fun a j => b.repr (u a) j) (fun a j => b.repr (z a) j)
  simpa only [orthonormal_coordinates_sq_distance] using h

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The same continuity inequality holds for the intrinsic-volume entropy of
finite vectors plus independent standard Hilbert-space Gaussian noise. -/
theorem abs_orthonormalPMFGaussian_entropy_sub_le
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite) (u z : α → E) :
    |(-(∫ x : E, orthonormalPMFGaussianDensity b p hp z x *
      Real.log (orthonormalPMFGaussianDensity b p hp z x))) -
      (-(∫ x : E, orthonormalPMFGaussianDensity b p hp u x *
        Real.log (orthonormalPMFGaussianDensity b p hp u x)))| ≤
      Real.sqrt (∫ a, ‖z a - u a‖ ^ 2 ∂p.toMeasure) * Real.sqrt (Fintype.card ι) := by
  rw [orthonormalPMFGaussian_entropy_eq, orthonormalPMFGaussian_entropy_eq]
  exact abs_finitePMFGaussianEntropy_orthonormal_sub_le b p hp u z

end Vtlean.Finitary
