import Vtlean.Finitary.WalkGaussianAffine
import Vtlean.Finitary.WalkNormMoments
import Vtlean.Finitary.ProjectedBranchInformation

/-! # Rank-dependent entropy increments of the actual projected walk

The entropy side is now assembled from proved affine invariance, actual PMF
coupling and norm moments, and the actual Gaussian information lower bound.
Orthogonal generator approximation and uniform scale inputs stay explicit.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {G ι E F : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Normalized generator energy and drift smallness discharge the actual
moment input of the Gaussian entropy increment theorem. -/
theorem projectedWalkGaussianInformation_entropy_increment_of_drift
    (b : OrthonormalBasis ι ℝ F) (P : E →L[ℝ] F) (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    (O : G → F ≃ₗᵢ[ℝ] F) {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ s ∈ S, ‖(O s).toContinuousLinearEquiv.toContinuousLinearMap.comp P -
      P.comp (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ δ)
    (hdrift : (n : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 ≤ 1 / 2) :
    generatorWalkGaussianEntropy S hS (n + 1)
        (fun g j => b.repr (P (centeredOrbit ρ S hS (n + 1) k g)) j) -
      generatorWalkGaussianEntropy S hS n
        (fun g j => b.repr (P (centeredOrbit ρ S hS n k g)) j) ≥
      generatorWalkGaussianInformation S hS n
        (fun g j => b.repr (P (centeredOrbit ρ S hS (n + 1) k g)) j) -
      δ * Real.sqrt (3 * (Fintype.card ι : ℝ) * (n : ℝ)) := by
  have h := projectedWalkGaussianInformation_entropy_increment_of_operator_error
    b P ρ S hS n k O hδ happrox
    (walkCenteredOrbit_norm_secondMoment_le_three_mul ρ S hS k henergy n hdrift)
  simpa only [mul_assoc, mul_left_comm] using h

noncomputable def orthogonalWalkGaussianEntropy
    (V : Submodule ℝ E) [CompleteSpace V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) : ℝ :=
  generatorWalkGaussianEntropy S hS n
    (fun g j => b.repr (V.orthogonalProjectionOnto (centeredOrbit ρ S hS n k g)) j)

/-- The orthogonal projection uses exactly the same centered observable as
the actual rank-dependent Gaussian information theorem. -/
theorem orthogonalWalkGaussian_entropy_increment_of_drift
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    (O : G → V ≃ₗᵢ[ℝ] V) {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ s ∈ S,
      ‖(O s).toContinuousLinearEquiv.toContinuousLinearMap.comp V.orthogonalProjectionOnto -
        V.orthogonalProjectionOnto.comp (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ δ)
    (hdrift : (n : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 ≤ 1 / 2) :
    orthogonalWalkGaussianEntropy V b ρ S hS (n + 1) k -
      orthogonalWalkGaussianEntropy V b ρ S hS n k ≥
      orthogonalWalkGaussianInformation V b ρ S hS n k -
        δ * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (n : ℝ)) := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have h := projectedWalkGaussianInformation_entropy_increment_of_drift
    b V.orthogonalProjectionOnto ρ S hS n k henergy O hδ happrox hdrift
  simpa only [orthogonalWalkGaussianEntropy, orthogonalWalkGaussianInformation,
    ← Module.finrank_eq_card_basis b.toBasis] using h

/-- The actual projected entropy increment has rank main term
`D/(376mK)` and error `δ sqrt(3Dn)`. All unresolved geometric and uniform
window hypotheses are listed explicitly. -/
theorem orthogonalWalkGaussian_entropy_increment_rank_bound
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    (O : G → V ≃ₗᵢ[ℝ] V) {δ m K lam : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ s ∈ S,
      ‖(O s).toContinuousLinearEquiv.toContinuousLinearMap.comp V.orthogonalProjectionOnto -
        V.orthogonalProjectionOnto.comp (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ δ)
    (hdrift : (n : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 ≤ 1 / 2)
    (hm : 0 < m) (hK : 0 < K) (hlam : 0 < lam) (hnoise : 1 ≤ m * K * lam)
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ 9 * m * K * lam)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ 9 * m * K * lam)
    (hD : ∀ s ∈ S, generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2)
    (hretained : (Module.finrank ℝ V : ℝ) * lam / 2 ≤
      projectionTrace V (walkEnergyAt ρ S hS k 1))
    (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤
      projectionTrace V (walkEnergyAt ρ S hS k 1) / 4) :
    orthogonalWalkGaussianEntropy V b ρ S hS (n + 1) k -
      orthogonalWalkGaussianEntropy V b ρ S hS n k ≥
      (Module.finrank ℝ V : ℝ) / (376 * m * K) -
        δ * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (n : ℝ)) := by
  have hinc := orthogonalWalkGaussian_entropy_increment_of_drift
    V b ρ S hS n k henergy O hδ happrox hdrift
  have hinfo := orthogonalWalkGaussianInformation_rank_div_bound
    V b ρ S hS n k hm hK hlam hnoise hprev hnext hD hretained hdefect
  linarith

end Vtlean.Finitary
