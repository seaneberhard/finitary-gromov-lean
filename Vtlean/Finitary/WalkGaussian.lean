import Vtlean.Finitary.PMFGaussian
import Vtlean.Finitary.WalkRange

/-! # Gaussian densities and entropy for the actual generator walk

The observable may be the coordinates of a projected orbit. Finite support
and word-ball support come from the already constructed product walk.
-/

namespace Vtlean.Finitary

open MeasureTheory
open scoped BigOperators

variable {G ι Κ : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [Fintype ι] [Fintype Κ]

noncomputable def generatorWalkGaussianDensity (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (start : G) (u : G → ι → ℝ) : (ι → ℝ) → ℝ :=
  finitePMFGaussianDensity (generatorWalk S hS n start) (generatorWalk_support_finite S hS n start) u

noncomputable def generatorWalkGaussianEntropy (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (u : G → ι → ℝ) : ℝ :=
  finitePMFGaussianEntropy (generatorWalk S hS n 1) (generatorWalk_support_finite S hS n 1) u

theorem generatorWalkGaussianDensity_eq_integral (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (start : G) (u : G → ι → ℝ) (x : ι → ℝ) :
    generatorWalkGaussianDensity S hS n start u x =
      ∫ g, coordinateGaussianDensity (u g) x ∂(generatorWalk S hS n start).toMeasure :=
  finitePMFGaussianDensity_eq_integral _ _ _ _

/-- Gaussian smoothing respects the actual first-step decomposition. -/
theorem generatorWalkGaussianDensity_succ_first (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (u : G → ι → ℝ) (x : ι → ℝ) :
    generatorWalkGaussianDensity S hS (n + 1) 1 u x =
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, generatorWalkGaussianDensity S hS n s u x := by
  simp_rw [generatorWalkGaussianDensity_eq_integral]
  simpa only [one_mul, smul_eq_mul] using generatorWalk_integral_succ_first S hS n 1
    (fun g => coordinateGaussianDensity (u g) x)

/-- A cover of the observable on the actual word ball bounds the smoothed
entropy of the actual walk, with its genuine PMF weights. -/
theorem generatorWalkGaussianEntropy_wordBall_cover [DecidableEq G] [Nonempty Κ]
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (u : G → ι → ℝ)
    (v : Κ → ι → ℝ) (r : ℝ)
    (hcover : ∀ g ∈ wordBall S n, ∃ b, ∑ j, (u g j - v b j) ^ 2 ≤ r ^ 2) :
    0 ≤ generatorWalkGaussianEntropy S hS n u -
      (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ∧
    generatorWalkGaussianEntropy S hS n u -
      (Fintype.card ι : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) ≤
      Real.log (Fintype.card Κ) + r ^ 2 / 2 := by
  apply finitePMFGaussianEntropy_of_cover _ _ u v r
  intro g hg
  exact hcover g (generatorWalk_support_wordBall S hS n hg)

end Vtlean.Finitary
