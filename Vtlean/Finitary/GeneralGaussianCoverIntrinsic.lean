import Vtlean.Finitary.GeneralGaussianCover
import Vtlean.Finitary.GeneralGaussianEntropyIntrinsic

/-! # Sharp general-law Gaussian covering bounds in intrinsic Hilbert-space volume -/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι Κ E Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An almost-everywhere intrinsic ball cover is the same squared-coordinate cover. -/
theorem orthonormal_generalGaussian_coord_cover (b : OrthonormalBasis ι ℝ E)
    (μ : Measure Ω) (u : Ω → E) (v : Κ → E) (r : ℝ)
    (hcover : ∀ᵐ a ∂μ, ∃ k, ‖u a - v k‖ ≤ r) :
    ∀ᵐ a ∂μ, ∃ k, ∑ j, (b.repr (u a) j - b.repr (v k) j) ^ 2 ≤ r ^ 2 := by
  filter_upwards [hcover] with a ha
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, ?_⟩
  rw [orthonormal_coordinates_sq_distance]
  exact pow_le_pow_left₀ (norm_nonneg _) hk 2

variable [Fintype Κ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Finite ball covers give finite intrinsic entropy for actual general random vectors. -/
theorem integrable_orthonormalGeneralGaussian_mul_log_of_cover
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (v : Κ → E) (r : ℝ)
    (hcover : ∀ᵐ a ∂μ, ∃ k, ‖u a - v k‖ ≤ r) :
    Integrable (fun x : E => orthonormalGeneralGaussianDensity b μ u x *
      Real.log (orthonormalGeneralGaussianDensity b μ u x)) :=
  (orthonormal_coordinates_measurePreserving b).integrable_comp_of_integrable
    (integrable_generalGaussianDensity_mul_log_of_cover μ _ (by fun_prop)
      (fun k j => b.repr (v k) j) r
      (orthonormal_generalGaussian_coord_cover b μ u v r hcover))

/-- The complete sharp Gaussian-cover inequality for actual general Hilbert-space smoothing. -/
theorem orthonormalGeneralGaussianEntropy_of_log_cover [Nonempty Κ]
    (b : OrthonormalBasis ι ℝ E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → E) (hu : Measurable u) (v : Κ → E) (r : ℝ)
    (hcover : ∀ᵐ a ∂μ, ∃ k, ‖u a - v k‖ ≤ r) :
    let D := Module.finrank ℝ E
    let h₀ := (D : ℝ) / 2 * (1 + Real.log (2 * Real.pi))
    0 ≤ orthonormalGeneralGaussianEntropy b μ u - h₀ ∧
    orthonormalGeneralGaussianEntropy b μ u - h₀ ≤
      Real.log (Fintype.card Κ) + (D : ℝ) / 2 * Real.log (1 + r ^ 2 / D) ∧
    Real.log (Fintype.card Κ) + (D : ℝ) / 2 * Real.log (1 + r ^ 2 / D) ≤
      Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  dsimp only
  rw [orthonormalGeneralGaussianEntropy_eq, Module.finrank_eq_card_basis b.toBasis]
  exact generalGaussianEntropy_of_log_cover μ _ (by fun_prop) (fun k j => b.repr (v k) j) r
    (orthonormal_generalGaussian_coord_cover b μ u v r hcover)

end Vtlean.Finitary
