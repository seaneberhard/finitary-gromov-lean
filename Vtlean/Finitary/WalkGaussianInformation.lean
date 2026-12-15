import Vtlean.Finitary.GaussianPMFInformation
import Vtlean.Finitary.WalkGaussianMoments
import Vtlean.Finitary.WalkGaussian

/-! # Actual first-generator Gaussian information

The first-generator density decomposition supplies the mixture hypothesis of
the finite-PMF entropy identity. Information is the actual uniformly weighted
average of finite measure KL divergences of the branch and unconditional laws.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

variable {G ι : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [Fintype ι]

noncomputable def generatorWalkGaussianInformation (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (u : G → ι → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ s ∈ S,
    (InformationTheory.klDiv
      (finitePMFGaussianMeasure (generatorWalk S hS n s) (generatorWalk_support_finite S hS n s) u)
      (finitePMFGaussianMeasure (generatorWalk S hS (n + 1) 1)
        (generatorWalk_support_finite S hS (n + 1) 1) u)).toReal

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
theorem generatorWalkGaussianInformation_eq_finitePMFInformation
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (u : G → ι → ℝ) :
    generatorWalkGaussianInformation S hS n u =
      finitePMFGaussianInformation (fun _ : S => (S.card : ℝ)⁻¹)
        (fun s => generatorWalk S hS n s.val) (fun s => generatorWalk_support_finite S hS n s.val)
        (fun _ => u) (generatorWalk S hS (n + 1) 1)
        (generatorWalk_support_finite S hS (n + 1) 1) u := by
  unfold generatorWalkGaussianInformation finitePMFGaussianInformation
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_coe_sort S (fun s =>
    (InformationTheory.klDiv
      (finitePMFGaussianMeasure (generatorWalk S hS n s) (generatorWalk_support_finite S hS n s) u)
      (finitePMFGaussianMeasure (generatorWalk S hS (n + 1) 1)
        (generatorWalk_support_finite S hS (n + 1) 1) u)).toReal)]

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
theorem generatorWalkGaussianInformation_nonneg
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (u : G → ι → ℝ) :
    0 ≤ generatorWalkGaussianInformation S hS n u := by
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun s _ => ENNReal.toReal_nonneg))

theorem generatorWalkGaussianDensity_eq_branch_mixture
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (u : G → ι → ℝ) (x : ι → ℝ) :
    finitePMFGaussianDensity (generatorWalk S hS (n + 1) 1)
      (generatorWalk_support_finite S hS (n + 1) 1) u x =
      ∑ s : S, (S.card : ℝ)⁻¹ * finitePMFGaussianDensity (generatorWalk S hS n s.val)
        (generatorWalk_support_finite S hS n s.val) u x := by
  rw [← Finset.mul_sum, Finset.sum_coe_sort S (fun s =>
    finitePMFGaussianDensity (generatorWalk S hS n s) (generatorWalk_support_finite S hS n s) u x)]
  exact generatorWalkGaussianDensity_succ_first S hS n u x

/-- First-generator Gaussian information is the actual unconditional entropy
minus the average of the genuine branch entropies. -/
theorem generatorWalkGaussianInformation_eq_entropy_sub
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (u : G → ι → ℝ) :
    generatorWalkGaussianInformation S hS n u = generatorWalkGaussianEntropy S hS (n + 1) u -
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, finitePMFGaussianEntropy (generatorWalk S hS n s)
        (generatorWalk_support_finite S hS n s) u := by
  rw [generatorWalkGaussianInformation_eq_finitePMFInformation,
    finitePMFGaussianInformation_eq_entropy_sub _ _ _ _ _ _ _
      (generatorWalkGaussianDensity_eq_branch_mixture S hS n u)]
  rw [← Finset.mul_sum, Finset.sum_coe_sort S (fun s =>
    finitePMFGaussianEntropy (generatorWalk S hS n s) (generatorWalk_support_finite S hS n s) u)]
  rfl

/-- Actual branch PMFs supply the coupling expectations in the entropy error.
Proxy entropies stay explicit until their affine isometries are constructed. -/
theorem generatorWalkGaussianInformation_transport_entropy
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (u : G → ι → ℝ) (v : G → G → ι → ℝ) :
    generatorWalkGaussianEntropy S hS (n + 1) u -
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, finitePMFGaussianEntropy (generatorWalk S hS n s)
        (generatorWalk_support_finite S hS n s) (v s) ≥
      generatorWalkGaussianInformation S hS n u - Real.sqrt (Fintype.card ι) *
      ((S.card : ℝ)⁻¹ * ∑ s ∈ S,
        Real.sqrt (∫ g, ∑ j, (v s g j - u g j) ^ 2 ∂(generatorWalk S hS n s).toMeasure)) := by
  have h := finitePMFGaussianInformation_transport_entropy
    (fun _ : S => (S.card : ℝ)⁻¹) (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun s => generatorWalk S hS n s.val) (fun s => generatorWalk_support_finite S hS n s.val)
    (fun _ => u) (fun s => v s.val) (generatorWalk S hS (n + 1) 1)
    (generatorWalk_support_finite S hS (n + 1) 1) u
    (generatorWalkGaussianDensity_eq_branch_mixture S hS n u)
  rw [← generatorWalkGaussianInformation_eq_finitePMFInformation] at h
  rw [← Finset.mul_sum, Finset.sum_coe_sort S (fun s =>
    finitePMFGaussianEntropy (generatorWalk S hS n s) (generatorWalk_support_finite S hS n s) (v s)),
    ← Finset.mul_sum, Finset.sum_coe_sort S (fun s =>
      Real.sqrt (∫ g, ∑ j, (v s g j - u g j) ^ 2 ∂(generatorWalk S hS n s).toMeasure))] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def orthogonalWalkGaussianInformation (V : Submodule ℝ E) [CompleteSpace V]
    (b : OrthonormalBasis ι ℝ V) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) : ℝ :=
  generatorWalkGaussianInformation S hS n
    (fun g j => b.repr (V.orthogonalProjectionOnto (centeredOrbit ρ S hS (n + 1) k g)) j)

omit [CompleteSpace E] [DiscreteMeasurableSpace G] in
theorem orthogonalWalkGaussianInformation_nonneg (V : Submodule ℝ E) [CompleteSpace V]
    (b : OrthonormalBasis ι ℝ V) (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) : 0 ≤ orthogonalWalkGaussianInformation V b ρ S hS n k :=
  generatorWalkGaussianInformation_nonneg _ _ _ _

/-- Average projected branch-mean energy is bounded by the actual first-step
image information. All moment ceilings come from the checked covariance theorem. -/
theorem orthogonalWalkGaussianInformation_branch_energy_bound
    (V : Submodule ℝ E) [CompleteSpace V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) {L : ℝ}
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ L)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ L)
    (hD : ∀ s ∈ S, generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)‖ ^ 2 ≤
      (2 + 5 * L) * orthogonalWalkGaussianInformation V b ρ S hS n k := by
  have h := Finset.sum_le_sum (s := S) (fun s hs =>
    orthogonalWalkBranchMean_gaussian_klDiv_bound V b ρ S hS n k hs hprev hnext (hD s hs))
  have hav := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) S.card))
  simp_rw [← Finset.mul_sum] at hav
  change _ ≤ (S.card : ℝ)⁻¹ * ((2 + 5 * L) * _) at hav
  simpa only [orthogonalWalkGaussianInformation, generatorWalkGaussianInformation,
    projectedWalkGaussianMeasure, projectedWalkBranchGaussianMeasure, mul_left_comm] using hav

end Vtlean.Finitary
