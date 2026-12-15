import Vtlean.Finitary.SeedBranchMeans
import Vtlean.Finitary.GeneratorPolar

/-! # Rank information from actual branch-mean norm budgets

The manuscript bounds conditional Gaussian moments using normalized generator
energy and the small mean defect. This route requires no directional entropy
smallness assumption and retains the actual conditional measure KL divergences.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {G E ι : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

/-- Direct control of the actual projected branch mean bounds both Gaussian
test moments, with no use of the unsmoothed directional walk entropy. -/
theorem orthogonalWalkBranchMean_gaussian_klDiv_bound_of_mean_norm
    (V : Submodule ℝ E) [CompleteSpace V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) (s : G) {L M : ℝ}
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ L)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ L)
    (hmean : ‖V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)‖ ^ 2 ≤ M) :
    ‖V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)‖ ^ 2 ≤ (2 + 2 * L + 2 * M) *
      (InformationTheory.klDiv
        (projectedWalkBranchGaussianMeasure b V.orthogonalProjectionOnto ρ S hS n k s)
        (projectedWalkGaussianMeasure b V.orthogonalProjectionOnto ρ S hS (n + 1) k)).toReal := by
  let q := V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)
  have hL : 0 ≤ L := (norm_nonneg _).trans hprev
  have hM : 0 ≤ M := (sq_nonneg _).trans hmean
  by_cases hq : q = 0
  · change ‖q‖ ^ 2 ≤ _
    rw [hq, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  · let v : V := ‖q‖⁻¹ • q
    have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hv : ‖v‖ = 1 := by
      change ‖‖q‖⁻¹ • q‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg q)]
      exact inv_mul_cancel₀ hn
    have hP : ‖(V.orthogonalProjectionOnto : E →L[ℝ] V).adjoint v‖ = 1 := by
      rw [V.adjoint_orthogonalProjectionOnto]
      simpa using hv
    have hinner : ⟪v, q⟫ = ‖q‖ := by
      simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    have hb := projectedWalkBranchGaussianMeasure_secondMoment_le b V.orthogonalProjectionOnto
      ρ S hS n k v s
    have hu := projectedWalkGaussianMeasure_secondMoment_le b V.orthogonalProjectionOnto
      ρ S hS (n + 1) k v
    rw [hv, hP, one_pow, mul_one] at hb hu
    change (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x ^ 2
      ∂projectedWalkBranchGaussianMeasure b V.orthogonalProjectionOnto ρ S hS n k s) ≤
      1 + ‖walkCovariance ρ S hS n k‖ + ⟪v, q⟫ ^ 2 at hb
    rw [hinner] at hb
    have hbM : (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x ^ 2
      ∂projectedWalkBranchGaussianMeasure b V.orthogonalProjectionOnto ρ S hS n k s) ≤
      1 + L + M := by linarith
    have huM : (∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x ^ 2
      ∂projectedWalkGaussianMeasure b V.orthogonalProjectionOnto ρ S hS (n + 1) k) ≤
      1 + L + M := by linarith
    have h := finitePMFGaussianMeasure_linearTest_mean_bound_klDiv
      (generatorWalk S hS n s) (generatorWalk_support_finite S hS n s)
      (fun g j => b.repr (V.orthogonalProjectionOnto (centeredOrbit ρ S hS (n + 1) k g)) j)
      (generatorWalk S hS (n + 1) 1) (generatorWalk_support_finite S hS (n + 1) 1)
      (fun g j => b.repr (V.orthogonalProjectionOnto (centeredOrbit ρ S hS (n + 1) k g)) j)
      (fun j => b.repr v j) 0 (1 + L + M) hbM huM
    change ((∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x
      ∂projectedWalkBranchGaussianMeasure b V.orthogonalProjectionOnto ρ S hS n k s) -
      ∫ x, gaussianLinearTest (fun j => b.repr v j) 0 x
      ∂projectedWalkGaussianMeasure b V.orthogonalProjectionOnto ρ S hS (n + 1) k) ^ 2 ≤ _ at h
    rw [projectedWalkBranchGaussianMeasure_linearTest_mean,
      projectedWalkGaussianMeasure_linearTest_mean, sub_zero] at h
    change ⟪v, q⟫ ^ 2 ≤ _ at h
    rw [hinner] at h
    change ‖q‖ ^ 2 ≤ 2 * (1 + L + M) *
      (InformationTheory.klDiv
        (projectedWalkBranchGaussianMeasure b V.orthogonalProjectionOnto ρ S hS n k s)
        (projectedWalkGaussianMeasure b V.orthogonalProjectionOnto ρ S hS (n + 1) k)).toReal at h
    change ‖q‖ ^ 2 ≤ _
    convert h using 1
    ring

/-- Averaging the direct norm-information estimate gives the actual first-step
image information bound under a common branch-mean norm budget. -/
theorem orthogonalWalkGaussianInformation_branch_energy_bound_of_mean_norm
    (V : Submodule ℝ E) [CompleteSpace V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (k : E) {L M : ℝ}
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ L)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ L)
    (hmean : ∀ s ∈ S, ‖V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)‖ ^ 2 ≤ M) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)‖ ^ 2 ≤
      (2 + 2 * L + 2 * M) * orthogonalWalkGaussianInformation V b ρ S hS n k := by
  have h := Finset.sum_le_sum (s := S) (fun s hs =>
    orthogonalWalkBranchMean_gaussian_klDiv_bound_of_mean_norm V b ρ S hS n k s
      hprev hnext (hmean s hs))
  have hav := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) S.card))
  simp_rw [← Finset.mul_sum] at hav
  change _ ≤ (S.card : ℝ)⁻¹ * ((2 + 2 * L + 2 * M) * _) at hav
  simpa only [orthogonalWalkGaussianInformation, generatorWalkGaussianInformation,
    projectedWalkGaussianMeasure, projectedWalkBranchGaussianMeasure, mul_left_comm] using hav

/-- The normalized seed and actual mean defect discharge the branch moment
input. Directional entropy smallness is absent from this theorem. -/
theorem orthogonalWalkGaussianInformation_rank_div_bound_of_seed_defect
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {e m K lam : ℝ} (hm : 0 < m) (hK : 0 < K) (hlam : 0 < lam)
    (hnoise : 1 ≤ m * K * lam)
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ 9 * m * K * lam)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ 9 * m * K * lam)
    (hsize : 2 * (S.card : ℝ) * (1 + e) ≤ 9 * m * K * lam)
    (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤ e)
    (hsmall : e ≤ projectionTrace V (walkEnergyAt ρ S hS k 1) / 4)
    (hretained : (Module.finrank ℝ V : ℝ) * lam / 2 ≤ projectionTrace V (walkEnergyAt ρ S hS k 1)) :
    (Module.finrank ℝ V : ℝ) / (304 * m * K) ≤
      orthogonalWalkGaussianInformation V b ρ S hS n k := by
  have he := orthogonalWalkBranchMean_energy_lower V ρ S hS n k hdefect
  have hi := orthogonalWalkGaussianInformation_branch_energy_bound_of_mean_norm
    V b ρ S hS n k hprev hnext
    (fun s hs => orthogonalWalkBranchMean_sq_le_of_average_defect V ρ S hS n k henergy hdefect hs)
  have hI := orthogonalWalkGaussianInformation_nonneg V b ρ S hS n k
  have hc : 2 + 2 * (9 * m * K * lam) + 2 * (2 * (S.card : ℝ) * (1 + e)) ≤
      38 * m * K * lam := by nlinarith
  have hs := hi.trans (mul_le_mul_of_nonneg_right hc hI)
  have hmain : (Module.finrank ℝ V : ℝ) * lam / 8 ≤
      38 * m * K * lam * orthogonalWalkGaussianInformation V b ρ S hS n k := by linarith
  apply (div_le_iff₀ (by positivity : 0 < 304 * m * K)).mpr
  apply (mul_le_mul_iff_right₀ hlam).mp
  nlinarith

/-- Actual leakage and the seed's mean-defect budget yield the rank entropy
increment without directional entropy smallness or assumed polar factors. -/
theorem orthogonalWalkGaussian_entropy_increment_of_seed_defect
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (n : ℕ) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {δ e m K lam : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 2)
    (hleak : ∀ s ∈ S, ‖projectionLeakage V (ρ s : E →L[ℝ] E)‖ ≤ δ)
    (hdrift : (n : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 ≤ 1 / 2)
    (hm : 0 < m) (hK : 0 < K) (hlam : 0 < lam) (hnoise : 1 ≤ m * K * lam)
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ 9 * m * K * lam)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ 9 * m * K * lam)
    (hsize : 2 * (S.card : ℝ) * (1 + e) ≤ 9 * m * K * lam)
    (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤ e)
    (hsmall : e ≤ projectionTrace V (walkEnergyAt ρ S hS k 1) / 4)
    (hretained : (Module.finrank ℝ V : ℝ) * lam / 2 ≤ projectionTrace V (walkEnergyAt ρ S hS k 1)) :
    orthogonalWalkGaussianEntropy V b ρ S hS (n + 1) k -
      orthogonalWalkGaussianEntropy V b ρ S hS n k ≥
      (Module.finrank ℝ V : ℝ) / (304 * m * K) -
        2 * δ * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (n : ℝ)) := by
  have hi := orthogonalWalkGaussianInformation_rank_div_bound_of_seed_defect
    V b ρ S hS n k henergy hm hK hlam hnoise hprev hnext hsize hdefect hsmall hretained
  have hinc := orthogonalWalkGaussian_entropy_increment_of_leakage
    V b ρ S hS hsym n k henergy hδ hδsmall hleak hdrift
  linarith

end Vtlean.Finitary
