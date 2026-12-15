import Vtlean.Finitary.GeometricTopSpace
import Vtlean.Finitary.CoefficientWalk

/-! # The actual geometric top space lies in the faithful coefficient space

Every energy range lies in the closed orbit span of the seed. Operator-norm
convergence preserves this fact for the geometric energy, and positive
eigenvectors then lie in the same space.
-/

namespace Vtlean.Finitary

open InnerProductSpace Module.End
open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The generator energy has range in the faithful coefficient space. -/
theorem walkEnergyAt_mem_coefficientSpace (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (x : G) (v : E) :
    walkEnergyAt ρ S hS k x v ∈ coefficientSpace ρ k := by
  rw [walkEnergyAt_eq_sum]
  simp only [smul_apply, sum_apply, rankOne_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro s _
  apply Submodule.smul_mem
  exact (coefficientSpace ρ k).sub_mem
    (coefficientSpace_invariant ρ k (x * s) (seed_mem_coefficientSpace ρ k))
    (coefficientSpace_invariant ρ k x (seed_mem_coefficientSpace ρ k))

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- Conjugation averaging preserves range in the coefficient space. -/
theorem energyAveraging_mem_coefficientSpace (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (k : E) (A : E →L[ℝ] E)
    (hA : ∀ v, A v ∈ coefficientSpace ρ k) (v : E) :
    energyAveraging ρ S A v ∈ coefficientSpace ρ k := by
  change orbitAverage (conjugationRepresentation ρ) S A v ∈ coefficientSpace ρ k
  rw [orbitAverage_apply]
  simp only [smul_apply, sum_apply, conjugationRepresentation_apply, operatorConjugation_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro s _
  exact coefficientSpace_invariant ρ k s (hA ((ρ s).symm v))

/-- Every actual conjugation-average iterate has range in the same space. -/
theorem energyAveraging_pow_mem_coefficientSpace (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ) (v : E) :
    (energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1) v ∈ coefficientSpace ρ k := by
  induction n generalizing v with
  | zero => exact walkEnergyAt_mem_coefficientSpace ρ S hS k 1 v
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact energyAveraging_mem_coefficientSpace ρ S k _ ih v

/-- Operator-norm convergence places the actual geometric energy range inside
the closed faithful coefficient space. -/
theorem geometricWalkEnergy_mem_coefficientSpace (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {t : ℝ} (ht : 1 ≤ t) (v : E) :
    geometricWalkEnergy ρ S hS k t v ∈ coefficientSpace ρ k := by
  have hs := (geometricWalkEnergy_hasSum ρ S hS k ht).mapL
    (ContinuousLinearMap.apply ℝ E v)
  apply ((coefficientMap ρ k).ker.isClosed_orthogonal).mem_of_tendsto hs.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro n
  apply Submodule.sum_mem
  intro i _
  change ((t⁻¹ * (1 - t⁻¹) ^ i) •
    (energyAveraging ρ S ^ i) (walkEnergyAt ρ S hS k 1)) v ∈ coefficientSpace ρ k
  rw [smul_apply]
  exact (coefficientSpace ρ k).smul_mem _
    (energyAveraging_pow_mem_coefficientSpace ρ S hS k i v)

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] [CompleteSpace E] in
/-- At positive cutoff, every high eigenvector lies in the range space. -/
theorem compactHighSpace_le_of_range_mem (A : E →L[ℝ] E) (W : Submodule ℝ E)
    (hA : ∀ v, A v ∈ W) {a : ℝ} (ha : 0 < a) : compactHighSpace A a ≤ W := by
  apply iSup_le
  intro μ v hv
  have hμ : (μ : ℝ) ≠ 0 := ne_of_gt (ha.trans_le μ.property.1)
  have he : A v = (μ : ℝ) • v := mem_eigenspace_iff.mp hv
  have h := W.smul_mem (μ : ℝ)⁻¹ (hA v)
  rwa [he, smul_smul, inv_mul_cancel₀ hμ, one_smul] at h

/-- The actual positive geometric top space is a subspace of the faithful
coefficient-function Hilbert space, rather than merely an ambient space. -/
theorem geometricWalkEnergy_top_le_coefficientSpace (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {t a : ℝ} (ht : 1 ≤ t) (ha : 0 < a) :
    compactHighSpace (geometricWalkEnergy ρ S hS k t) a ≤ coefficientSpace ρ k :=
  compactHighSpace_le_of_range_mem _ _ (geometricWalkEnergy_mem_coefficientSpace ρ S hS k ht) ha

/-- Literal inclusion of the selected top space is a linear isometry into the
faithful coefficient space; its norm is the same ambient Hilbert norm. -/
noncomputable def geometricTopCoefficientInclusion (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {t a : ℝ} (ht : 1 ≤ t) (ha : 0 < a) :
    compactHighSpace (geometricWalkEnergy ρ S hS k t) a →ₗᵢ[ℝ] coefficientSpace ρ k where
  toLinearMap := Submodule.inclusion (geometricWalkEnergy_top_le_coefficientSpace ρ S hS k ht ha)
  norm_map' _ := rfl

/-- Coefficient functions distinguish every pair of vectors in the actual
geometric top space. -/
theorem coefficientMap_injective_geometricTop (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {t a : ℝ} (ht : 1 ≤ t) (ha : 0 < a) :
    Function.Injective (fun v : compactHighSpace (geometricWalkEnergy ρ S hS k t) a =>
      coefficientMap ρ k (v : E)) := by
  intro u v huv
  have h := coefficientMap_injective ρ k
    (show coefficientMap ρ k (geometricTopCoefficientInclusion ρ S hS k ht ha u) =
      coefficientMap ρ k (geometricTopCoefficientInclusion ρ S hS k ht ha v) from huv)
  exact (geometricTopCoefficientInclusion ρ S hS k ht ha).injective h

end Vtlean.Finitary
