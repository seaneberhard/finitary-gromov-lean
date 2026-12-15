import Vtlean.Finitary.GaussianVolume

/-! # Basis independence of Gaussian smoothing -/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι κ E α : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The log Gaussian density depends only on dimension and distance. -/
theorem log_coordinateGaussianDensity_orthonormal (b : OrthonormalBasis ι ℝ E)
    (u x : E) :
    Real.log (coordinateGaussianDensity (fun i => b.repr u i) (fun i => b.repr x i)) =
      (Module.finrank ℝ E : ℝ) * Real.log (Real.sqrt (2 * Real.pi))⁻¹ - ‖x - u‖ ^ 2 / 2 := by
  rw [log_coordinateGaussianDensity, Finset.sum_sub_distrib, ← Finset.sum_div,
    orthonormal_coordinates_sq_distance]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Module.finrank_eq_card_basis b.toBasis]

/-- Explicit intrinsic formula for the Gaussian kernel. -/
theorem coordinateGaussianDensity_orthonormal_eq_exp (b : OrthonormalBasis ι ℝ E)
    (u x : E) :
    coordinateGaussianDensity (fun i => b.repr u i) (fun i => b.repr x i) =
      Real.exp ((Module.finrank ℝ E : ℝ) * Real.log (Real.sqrt (2 * Real.pi))⁻¹ -
        ‖x - u‖ ^ 2 / 2) := by
  rw [← log_coordinateGaussianDensity_orthonormal b u x,
    Real.exp_log (coordinateGaussianDensity_pos _ _)]

/-- Changing orthonormal bases, including their index types, leaves the
Gaussian density unchanged pointwise. -/
theorem coordinateGaussianDensity_basis_independent
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) (u x : E) :
    coordinateGaussianDensity (fun i => b.repr u i) (fun i => b.repr x i) =
      coordinateGaussianDensity (fun i => c.repr u i) (fun i => c.repr x i) := by
  apply Real.log_injOn_pos (coordinateGaussianDensity_pos _ _) (coordinateGaussianDensity_pos _ _)
  rw [log_coordinateGaussianDensity_orthonormal, log_coordinateGaussianDensity_orthonormal]

/-- The Hilbert-space finite-mixture density is independent of its defining basis. -/
theorem orthonormalPMFGaussianDensity_basis_independent
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (p : PMF α) (hp : p.support.Finite) (u : α → E) (x : E) :
    orthonormalPMFGaussianDensity b p hp u x = orthonormalPMFGaussianDensity c p hp u x := by
  unfold orthonormalPMFGaussianDensity
  simp only [finitePMFGaussianDensity_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [coordinateGaussianDensity_basis_independent b c]

/-- The coordinate entropy is independent of the orthonormal basis used. -/
theorem finitePMFGaussianEntropy_basis_independent [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (p : PMF α) (hp : p.support.Finite) (u : α → E) :
    finitePMFGaussianEntropy p hp (fun a i => b.repr (u a) i) =
      finitePMFGaussianEntropy p hp (fun a i => c.repr (u a) i) := by
  rw [← orthonormalPMFGaussian_entropy_eq b, ← orthonormalPMFGaussian_entropy_eq c]
  simp_rw [orthonormalPMFGaussianDensity_basis_independent b c]

end Vtlean.Finitary
