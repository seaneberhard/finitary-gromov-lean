import Vtlean.Finitary.CompressedPolar
import Vtlean.Finitary.ProjectedEntropyIncrement

/-! # Generator polar factors and entropy increments from actual leakage

Symmetry supplies inverse leakage. Constructed polar factors discharge the
operator approximation input of the actual Gaussian entropy increment.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A symmetric generator set supplies an actual family of orthogonal polar
factors, with quadratic compressed error and linear full projected error. -/
theorem exists_generator_orthogonal_polar_family
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 2)
    (hleak : ∀ s ∈ S, ‖projectionLeakage V (ρ s : E →L[ℝ] E)‖ ≤ δ) :
    ∃ O : G → V ≃ₗᵢ[ℝ] V, ∀ s ∈ S,
      ((O s : V →L[ℝ] V).adjoint.comp (orthogonalCompression V (ρ s))).IsPositive ∧
      ‖orthogonalCompression V (ρ s) - (O s : V →L[ℝ] V)‖ ≤ δ ^ 2 ∧
      ‖(O s : V →L[ℝ] V).comp V.orthogonalProjectionOnto -
        V.orthogonalProjectionOnto.comp (ρ s : E →L[ℝ] E)‖ ≤ 2 * δ := by
  classical
  have hex (s : G) : ∃ O : V ≃ₗᵢ[ℝ] V, s ∈ S →
      ((O : V →L[ℝ] V).adjoint.comp (orthogonalCompression V (ρ s))).IsPositive ∧
      ‖orthogonalCompression V (ρ s) - (O : V →L[ℝ] V)‖ ≤ δ ^ 2 ∧
      ‖(O : V →L[ℝ] V).comp V.orthogonalProjectionOnto -
        V.orthogonalProjectionOnto.comp (ρ s : E →L[ℝ] E)‖ ≤ 2 * δ := by
    by_cases hs : s ∈ S
    · have hi : ‖projectionLeakage V ((ρ s).symm : E →L[ℝ] E)‖ ≤ δ := by
        simpa only [map_inv, LinearIsometryEquiv.inv_def] using hleak s⁻¹ (hsym s hs)
      obtain ⟨O, hO⟩ := orthogonalCompression_exists_polar_full_error
        V (ρ s) hδ hδsmall (hleak s hs) hi
      exact ⟨O, fun _ => hO⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ V, fun h => (hs h).elim⟩
  choose O hO using hex
  exact ⟨O, hO⟩

variable {ι : Type*} [Fintype ι] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The actual projected entropy increment now follows from generator leakage,
with the polar factors and their approximation constructed inside the proof. -/
theorem orthogonalWalkGaussian_entropy_increment_of_leakage
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 2)
    (hleak : ∀ s ∈ S, ‖projectionLeakage V (ρ s : E →L[ℝ] E)‖ ≤ δ)
    (hdrift : (n : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 ≤ 1 / 2) :
    orthogonalWalkGaussianEntropy V b ρ S hS (n + 1) k -
      orthogonalWalkGaussianEntropy V b ρ S hS n k ≥
      orthogonalWalkGaussianInformation V b ρ S hS n k -
        2 * δ * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (n : ℝ)) := by
  obtain ⟨O, hO⟩ := exists_generator_orthogonal_polar_family V ρ S hsym hδ hδsmall hleak
  exact orthogonalWalkGaussian_entropy_increment_of_drift V b ρ S hS n k henergy O
    (mul_nonneg (by norm_num) hδ) (fun s hs => (hO s hs).2.2) hdrift

/-- The rank-dependent entropy increment uses actual leakage rather than an
assumed polar factor or operator approximation. Uniform scale inputs remain
explicit, as in the checked rank information lower bound. -/
theorem orthogonalWalkGaussian_entropy_increment_rank_of_leakage
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {δ m K lam : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 2)
    (hleak : ∀ s ∈ S, ‖projectionLeakage V (ρ s : E →L[ℝ] E)‖ ≤ δ)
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
        2 * δ * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (n : ℝ)) := by
  have hinc := orthogonalWalkGaussian_entropy_increment_of_leakage
    V b ρ S hS hsym n k henergy hδ hδsmall hleak hdrift
  have hinfo := orthogonalWalkGaussianInformation_rank_div_bound
    V b ρ S hS n k hm hK hlam hnoise hprev hnext hD hretained hdefect
  linarith

/-- The actual geometric top space supplies leakage and retained rank energy
internally. Only the remaining interval and smallness inputs are listed. -/
theorem geometricTopSpaceGaussian_entropy_increment_rank_bound
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t a : ℝ} (ht : 2 ≤ t) (ha : 0 < a)
    (hcut : ‖geometricWalkEnergy ρ S hS k t‖ / 2 ≤ a)
    [FiniteDimensional ℝ (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)]
    (b : OrthonormalBasis ι ℝ (compactHighSpace (geometricWalkEnergy ρ S hS k t) a))
    (hgap : ∀ μ ∈ spectrum ℝ (geometricWalkEnergy ρ S hS k t),
      ‖geometricWalkEnergy ρ S hS k t‖ ^ 2 / 64 ≤ |a - μ|)
    (hsmall : 128 * Real.sqrt (S.card : ℝ) /
      (‖geometricWalkEnergy ρ S hS k t‖ ^ 2 * Real.sqrt t) ≤ 1 / 2)
    (n : ℕ) (hdrift : (n : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 ≤ 1 / 2)
    {m K : ℝ} (hm : 0 < m) (hK : 0 < K)
    (hnoise : 1 ≤ m * K * ‖geometricWalkEnergy ρ S hS k t‖)
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ 9 * m * K * ‖geometricWalkEnergy ρ S hS k t‖)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ 9 * m * K * ‖geometricWalkEnergy ρ S hS k t‖)
    (hD : ∀ s ∈ S, generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2)
    (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤
      projectionTrace (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)
        (walkEnergyAt ρ S hS k 1) / 4) :
    let V := compactHighSpace (geometricWalkEnergy ρ S hS k t) a
    let δ := 128 * Real.sqrt (S.card : ℝ) /
      (‖geometricWalkEnergy ρ S hS k t‖ ^ 2 * Real.sqrt t)
    orthogonalWalkGaussianEntropy V b ρ S hS (n + 1) k -
      orthogonalWalkGaussianEntropy V b ρ S hS n k ≥
      (Module.finrank ℝ V : ℝ) / (376 * m * K) -
        2 * δ * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (n : ℝ)) := by
  let V := compactHighSpace (geometricWalkEnergy ρ S hS k t) a
  let δ := 128 * Real.sqrt (S.card : ℝ) /
    (‖geometricWalkEnergy ρ S hS k t‖ ^ 2 * Real.sqrt t)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hleak (s : G) (hs : s ∈ S) : ‖projectionLeakage V (ρ s : E →L[ℝ] E)‖ ≤ δ :=
    geometricWalkEnergy_top_leakage_norm_le ρ S hS k henergy ht ha hgap hs
  have hinc := orthogonalWalkGaussian_entropy_increment_of_leakage
    V b ρ S hS hsym n k henergy hδ hsmall hleak hdrift
  have hinfo := geometricTopSpaceGaussianInformation_rank_div_bound
    ρ S hS k henergy (by linarith : 1 ≤ t) ha hcut b n hm hK hnoise hprev hnext hD hdefect
  change _ ≥ (Module.finrank ℝ V : ℝ) / (376 * m * K) -
    2 * δ * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (n : ℝ))
  linarith

end Vtlean.Finitary
