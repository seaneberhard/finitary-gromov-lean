import Vtlean.Finitary.GaussianLogCover
import Vtlean.Finitary.GaussianVolume

/-! # Logarithmic covering bounds for actual finite PMF and Hilbert-space laws -/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {α ι Κ : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype ι] [Fintype Κ] [Nonempty Κ]

/-- Only points in the genuine PMF support need to be covered. -/
theorem finitePMFGaussianEntropy_of_log_cover (p : PMF α) (hp : p.support.Finite)
    (u : α → ι → ℝ) (v : Κ → ι → ℝ) (r : ℝ)
    (hcover : ∀ a ∈ p.support, ∃ b, ∑ j, (u a j - v b j) ^ 2 ≤ r ^ 2) :
    0 ≤ finitePMFGaussianEntropy p hp u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ∧
    finitePMFGaussianEntropy p hp u - (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      Real.log (Fintype.card Κ) +
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) ∧
    Real.log (Fintype.card Κ) +
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) ≤
      Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  apply gaussianMixtureEntropy_of_log_cover _ _ (fun _ => ENNReal.toReal_nonneg)
    (finitePMF_support_weights_sum p hp) v r
  intro a
  exact hcover a.val (hp.mem_toFinset.mp a.property)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sharp term applies to intrinsic Hilbert-space covering balls. -/
theorem finitePMFGaussianEntropy_orthonormal_log_cover
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (v : Κ → E) (r : ℝ)
    (hcover : ∀ a ∈ p.support, ∃ k, ‖u a - v k‖ ≤ r) :
    0 ≤ finitePMFGaussianEntropy p hp (fun a i => b.repr (u a) i) -
      (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ∧
    finitePMFGaussianEntropy p hp (fun a i => b.repr (u a) i) -
      (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      Real.log (Fintype.card Κ) +
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) ∧
    Real.log (Fintype.card Κ) +
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) ≤
      Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  apply finitePMFGaussianEntropy_of_log_cover p hp _ (fun k i => b.repr (v k) i) r
  intro a ha
  obtain ⟨k, hk⟩ := hcover a ha
  refine ⟨k, ?_⟩
  rw [orthonormal_coordinates_sq_distance]
  exact pow_le_pow_left₀ (norm_nonneg _) hk 2

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The smoothed law's actual intrinsic-volume entropy obeys the complete
lower, logarithmic, and quadratic covering chain. -/
theorem orthonormalPMFGaussian_entropy_log_cover
    (b : OrthonormalBasis ι ℝ E) (p : PMF α) (hp : p.support.Finite)
    (u : α → E) (v : Κ → E) (r : ℝ)
    (hcover : ∀ a ∈ p.support, ∃ k, ‖u a - v k‖ ≤ r) :
    let h := -(∫ x : E, orthonormalPMFGaussianDensity b p hp u x *
      Real.log (orthonormalPMFGaussianDensity b p hp u x))
    let h₀ := (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi))
    0 ≤ h - h₀ ∧ h - h₀ ≤ Real.log (Fintype.card Κ) +
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) ∧
      Real.log (Fintype.card Κ) +
        (Fintype.card ι : ℝ) / 2 * Real.log (1 + r ^ 2 / Fintype.card ι) ≤
        Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  dsimp only
  rw [orthonormalPMFGaussian_entropy_eq]
  exact finitePMFGaussianEntropy_orthonormal_log_cover b p hp u v r hcover

end Vtlean.Finitary
