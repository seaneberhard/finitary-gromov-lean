import Vtlean.Finitary.GaussianCoordinates
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Gaussian mixture entropy with respect to Hilbert-space volume -/
namespace Vtlean.Finitary
open MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {ι E α Κ : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Orthonormal coordinates preserve intrinsic volume, including the passage
from Euclidean `L²` coordinates to the ordinary finite function space. -/
theorem orthonormal_coordinates_measurePreserving (b : OrthonormalBasis ι ℝ E) :
    MeasurePreserving (fun x i => b.repr x i) volume volume :=
  (PiLp.volume_preserving_ofLp ι).comp b.measurePreserving_repr

/-- Coordinate change for scalar integrals needs no integrability hypothesis. -/
theorem integral_orthonormal_coordinates (b : OrthonormalBasis ι ℝ E)
    (f : (ι → ℝ) → ℝ) :
    (∫ x : E, f (fun i => b.repr x i)) = ∫ y, f y := by
  let e := b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  exact (orthonormal_coordinates_measurePreserving b).integral_comp e.measurableEmbedding f

/-- A smoothed finite-PMF density expressed on the Hilbert space itself. -/
noncomputable def orthonormalPMFGaussianDensity (b : OrthonormalBasis ι ℝ E)
    (p : PMF α) (hp : p.support.Finite) (u : α → E) (x : E) : ℝ :=
  finitePMFGaussianDensity p hp (fun a i => b.repr (u a) i) (fun i => b.repr x i)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Intrinsic-volume differential entropy equals the already established
coordinate entropy. -/
theorem orthonormalPMFGaussian_entropy_eq (b : OrthonormalBasis ι ℝ E)
    (p : PMF α) (hp : p.support.Finite) (u : α → E) :
    -(∫ x : E, orthonormalPMFGaussianDensity b p hp u x *
      Real.log (orthonormalPMFGaussianDensity b p hp u x)) =
      finitePMFGaussianEntropy p hp (fun a i => b.repr (u a) i) := by
  unfold orthonormalPMFGaussianDensity
  rw [integral_orthonormal_coordinates b (fun y =>
    finitePMFGaussianDensity p hp (fun a i => b.repr (u a) i) y *
    Real.log (finitePMFGaussianDensity p hp (fun a i => b.repr (u a) i) y))]
  rfl

/-- The transported entropy integral is absolutely integrable. -/
theorem integrable_orthonormalPMFGaussian_mul_log (b : OrthonormalBasis ι ℝ E)
    (p : PMF α) (hp : p.support.Finite) (u : α → E) :
    Integrable (fun x : E => orthonormalPMFGaussianDensity b p hp u x *
      Real.log (orthonormalPMFGaussianDensity b p hp u x)) := by
  exact (orthonormal_coordinates_measurePreserving b).integrable_comp_of_integrable
    (integrable_finitePMFGaussianDensity_mul_log p hp (fun a i => b.repr (u a) i))

/-- Cover bounds now hold for differential entropy integrated against
intrinsic Hilbert-space volume. -/
theorem orthonormalPMFGaussian_entropy_cover [Fintype Κ] [Nonempty Κ]
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (v : Κ → E) (r : ℝ)
    (hcover : ∀ a ∈ p.support, ∃ k, ‖u a - v k‖ ≤ r) :
    let h := -(∫ x : E, orthonormalPMFGaussianDensity b p hp u x *
      Real.log (orthonormalPMFGaussianDensity b p hp u x))
    let h₀ := (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi))
    0 ≤ h - h₀ ∧ h - h₀ ≤ Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  dsimp only
  rw [orthonormalPMFGaussian_entropy_eq]
  exact finitePMFGaussianEntropy_orthonormal_cover b p hp u v r hcover

end Vtlean.Finitary
