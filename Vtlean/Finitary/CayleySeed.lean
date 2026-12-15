import Vtlean.Finitary.CayleyEntropy
import Vtlean.Finitary.CayleyEnergy

/-!
# A compatible seed and entropy time for a single generating set

Remove the identity once, preserving all word balls. Both the regular seed and
the product-walk entropy bound then use this same symmetric generating set.
-/

namespace Vtlean.Finitary

open scoped lp

variable {G : Type*} [Group G] [DecidableEq G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Seed and entropy radii are independent. This is needed for the manuscript's
seed radius `R^0.4` and entropy radius `R`, including finite groups whose large
ball is already exhaustive. Nonexhaustion is required only at the seed radius. -/
theorem exists_compatible_seed_and_entropy_time_two_scale (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (r : ℕ) (d₀ : ℝ) (hr : 2 ≤ r) (hd₀ : 1 ≤ d₀)
    (hscale : 8 * dyadicAnnuli r d₀ ≤ r)
    (hvol₀ : ((wordBall S r).card : ℝ) ≤ (r : ℝ) ^ d₀)
    (hproper : ∃ g : G, g ∉ wordBall S r)
    {R d : ℝ} (hR : 1 ≤ R) (hlog : 40 ≤ Real.log R) (hd : 0 ≤ d)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d) :
    ∃ hT : (S.erase 1).Nonempty, ∃ n : ℕ,
      R ^ (0.6 : ℝ) < n ∧ (n : ℝ) ≤ R ^ (0.65 : ℝ) ∧
      (n : ℝ) * (generatorEntropy (S.erase 1) hT n -
        generatorEntropy (S.erase 1) hT (n - 1)) ≤ 40 * d ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ (1024 / (Real.log 2) ^ 2) * (d₀ * Real.log r / r) ^ 2 ∧
        ∃ φ : ℓ²(G, ℂ),
          RegularSeedProperties (S.erase 1) ε
            (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) (S.erase 1)) ε φ) := by
  have hT := erase_one_nonempty_of_proper_ball S hsym hgen r hproper
  have hsymT := symmetric_erase_one S hsym
  have hgenT : Subgroup.closure (S.erase 1 : Set G) = ⊤ := by rw [closure_erase_one, hgen]
  obtain ⟨n, hn0, hn1, hn2⟩ := exists_good_generator_entropy_time (S.erase 1) hT hsymT
    (Finset.notMem_erase 1 S) hgenT hR hlog hd (by simpa using hvol)
  obtain ⟨ε, hε, heps, i, _, c, _, hf⟩ := exists_regular_seed_of_polynomial_growth
    (S.erase 1) hT hsymT hgenT r d₀ hr hd₀ hscale (by simpa using hvol₀) (by simpa using hproper)
  exact ⟨hT, n, hn0, hn1, hn2, ε, hε, heps,
    c • ballCutoff (S.erase 1) hsymT hgenT i (r / (4 * dyadicAnnuli r d₀)), hf⟩

/-- Finite-scale input for the remaining covariance and martingale arguments.
The seed is explicitly a filtered vector, so the checked mean-defect theorem
remains applicable. No identity-free assumption is imposed on the input `S`. -/
theorem exists_compatible_seed_and_entropy_time (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (R : ℕ) (d : ℝ) (hR : 2 ≤ R) (hd : 1 ≤ d)
    (hlog : 40 ≤ Real.log R) (hscale : 8 * dyadicAnnuli R d ≤ R)
    (hvol : ((wordBall S R).card : ℝ) ≤ (R : ℝ) ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S R) :
    ∃ hT : (S.erase 1).Nonempty, ∃ n : ℕ,
      (R : ℝ) ^ (0.6 : ℝ) < n ∧ (n : ℝ) ≤ (R : ℝ) ^ (0.65 : ℝ) ∧
      (n : ℝ) * (generatorEntropy (S.erase 1) hT n -
        generatorEntropy (S.erase 1) hT (n - 1)) ≤ 40 * d ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ (1024 / (Real.log 2) ^ 2) * (d * Real.log R / R) ^ 2 ∧
        ∃ φ : ℓ²(G, ℂ),
          RegularSeedProperties (S.erase 1) ε
            (lowPassOp (representationLaplacian (rightRegular (𝕜 := ℂ)) (S.erase 1)) ε φ) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  exact exists_compatible_seed_and_entropy_time_two_scale S hsym hgen R d hR hd hscale
    hvol hproper hR' hlog (by linarith) (by simpa using hvol)

end Vtlean.Finitary
