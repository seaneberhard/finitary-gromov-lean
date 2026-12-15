import Vtlean.Finitary.WalkGaussianInformation
import Vtlean.Finitary.GeometricTopSpace

/-! # Retained projected energy and rank-dependent Gaussian information

The existing retained compression trace is converted to actual projected
generator energy. An explicit mean-defect budget transfers this to first-step
branch means and hence to the already constructed Gaussian information.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace α] [MeasurableSingletonClass α]

theorem projectionTrace_pmfSecondMoment (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (p : PMF α) (hp : p.support.Finite) (f : α → E) :
    projectionTrace V (pmfSecondMoment p f) =
      ∫ a, ‖V.orthogonalProjectionOnto (f a)‖ ^ 2 ∂p.toMeasure := by
  let b := stdOrthonormalBasis ℝ V
  rw [projectionTrace_eq_trace, starProjection_trace_eq_coordinateEnergy_general V b,
    coordinateEnergy_secondMoment _ p hp, coordinateMoment_eq_integral _ p hp]
  congr 1
  funext a
  simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
    b.sum_sq_inner_right (V.orthogonalProjectionOnto (f a))

omit [CompleteSpace E] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A squared reverse triangle estimate with the manuscript's exact constants. -/
theorem orthogonalProjection_mean_energy_lower (V : Submodule ℝ E) [CompleteSpace V]
    (a c : E) :
    ‖V.orthogonalProjectionOnto a‖ ^ 2 / 2 - ‖a - c‖ ^ 2 ≤
      ‖V.orthogonalProjectionOnto c‖ ^ 2 := by
  have he : V.orthogonalProjectionOnto a =
      V.orthogonalProjectionOnto c + V.orthogonalProjectionOnto (a - c) := by
    rw [map_sub]
    abel
  have htri : ‖V.orthogonalProjectionOnto a‖ ≤ ‖V.orthogonalProjectionOnto c‖ + ‖a - c‖ := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _) (V.norm_orthogonalProjectionOnto_apply_le _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖V.orthogonalProjectionOnto c‖ - ‖a - c‖)]

variable {G ι : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [Fintype ι]

theorem projectionTrace_walkEnergyAt_one (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E) :
    projectionTrace V (walkEnergyAt ρ S hS k 1) =
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖V.orthogonalProjectionOnto (ρ s k - k)‖ ^ 2 := by
  have he : walkEnergyAt ρ S hS k 1 =
      pmfSecondMoment (PMF.uniformOfFinset S hS) (fun s => ρ s k - k) := by simp [walkEnergyAt]
  rw [he, projectionTrace_pmfSecondMoment V _ (by simp), integral_uniform_generators]
  rfl

/-- The actual mean-defect budget transfers retained generator energy to the
actual projected first-generator branch means. -/
theorem orthogonalWalkBranchMean_energy_lower
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) {e : ℝ}
    (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤ e) :
    projectionTrace V (walkEnergyAt ρ S hS k 1) / 2 - e ≤
      (S.card : ℝ)⁻¹ * ∑ s ∈ S,
        ‖V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)‖ ^ 2 := by
  have hs := Finset.sum_le_sum (s := S) (fun s _ =>
    orthogonalProjection_mean_energy_lower V (ρ s k - k) (walkBranchMean ρ S n k s))
  change (∑ s ∈ S, (‖V.orthogonalProjectionOnto (ρ s k - k)‖ ^ 2 / 2 -
    ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2)) ≤
    ∑ s ∈ S, ‖V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)‖ ^ 2 at hs
  rw [Finset.sum_sub_distrib] at hs
  rw [← Finset.sum_div] at hs
  have hav := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) S.card))
  rw [projectionTrace_walkEnergyAt_one]
  nlinarith

/-- Quarter-retained mean energy yields the quantitative information lower
bound, with the exact actual projection trace and mean-defect budget. -/
theorem orthogonalWalkGaussianInformation_retained_trace_bound
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) {L : ℝ}
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ L)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ L)
    (hD : ∀ s ∈ S, generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2)
    (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤
      projectionTrace V (walkEnergyAt ρ S hS k 1) / 4) :
    projectionTrace V (walkEnergyAt ρ S hS k 1) / 4 ≤
      (2 + 5 * L) * orthogonalWalkGaussianInformation V b ρ S hS n k := by
  have he := orthogonalWalkBranchMean_energy_lower V ρ S hS n k hdefect
  have hi := orthogonalWalkGaussianInformation_branch_energy_bound V b ρ S hS n k hprev hnext hD
  linarith

/-- The retained top-space trace gives a rank-dependent information estimate.
The spectral trace and small mean-defect conditions stay explicit. -/
theorem orthogonalWalkGaussianInformation_rank_bound
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) {L lam : ℝ}
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ L)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ L)
    (hD : ∀ s ∈ S, generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2)
    (hretained : (Module.finrank ℝ V : ℝ) * lam / 2 ≤ projectionTrace V (walkEnergyAt ρ S hS k 1))
    (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤
      projectionTrace V (walkEnergyAt ρ S hS k 1) / 4) :
    (Module.finrank ℝ V : ℝ) * lam / 8 ≤
      (2 + 5 * L) * orthogonalWalkGaussianInformation V b ρ S hS n k := by
  have hi := orthogonalWalkGaussianInformation_retained_trace_bound V b ρ S hS n k
    hprev hnext hD hdefect
  linarith

/-- Once Gaussian noise is absorbed into the manuscript scale budget, the
rank-dependent lower bound has the required `D / (C m K)` form. -/
theorem orthogonalWalkGaussianInformation_rank_div_bound
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) {m K lam : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hlam : 0 < lam) (hnoise : 1 ≤ m * K * lam)
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ 9 * m * K * lam)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ 9 * m * K * lam)
    (hD : ∀ s ∈ S, generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2)
    (hretained : (Module.finrank ℝ V : ℝ) * lam / 2 ≤ projectionTrace V (walkEnergyAt ρ S hS k 1))
    (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤
      projectionTrace V (walkEnergyAt ρ S hS k 1) / 4) :
    (Module.finrank ℝ V : ℝ) / (376 * m * K) ≤
      orthogonalWalkGaussianInformation V b ρ S hS n k := by
  have hi := orthogonalWalkGaussianInformation_rank_bound V b ρ S hS n k hprev hnext hD hretained hdefect
  have hI := orthogonalWalkGaussianInformation_nonneg V b ρ S hS n k
  have hc : 2 + 5 * (9 * m * K * lam) ≤ 47 * m * K * lam := by nlinarith
  have hs := hi.trans (mul_le_mul_of_nonneg_right hc hI)
  apply (div_le_iff₀ (by positivity : 0 < 376 * m * K)).mpr
  apply (mul_le_mul_iff_right₀ hlam).mp
  nlinarith

/-- For the actual geometric top space, the retained rank trace is proved
from the resolvent theorem rather than supplied as a replacement hypothesis. -/
theorem geometricTopSpaceGaussianInformation_rank_div_bound
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t a : ℝ} (ht : 1 ≤ t) (ha : 0 < a)
    (hcut : ‖geometricWalkEnergy ρ S hS k t‖ / 2 ≤ a)
    [FiniteDimensional ℝ (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)]
    (b : OrthonormalBasis ι ℝ (compactHighSpace (geometricWalkEnergy ρ S hS k t) a))
    (n : ℕ) {m K : ℝ} (hm : 0 < m) (hK : 0 < K)
    (hnoise : 1 ≤ m * K * ‖geometricWalkEnergy ρ S hS k t‖)
    (hprev : ‖walkCovariance ρ S hS n k‖ ≤ 9 * m * K * ‖geometricWalkEnergy ρ S hS k t‖)
    (hnext : ‖walkCovariance ρ S hS (n + 1) k‖ ≤ 9 * m * K * ‖geometricWalkEnergy ρ S hS k t‖)
    (hD : ∀ s ∈ S, generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2)
    (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤
      projectionTrace (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)
        (walkEnergyAt ρ S hS k 1) / 4) :
    (Module.finrank ℝ (compactHighSpace (geometricWalkEnergy ρ S hS k t) a) : ℝ) / (376 * m * K) ≤
      orthogonalWalkGaussianInformation (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)
        b ρ S hS n k := by
  let A := geometricWalkEnergy ρ S hS k t
  let V := compactHighSpace A a
  have hA : A.IsPositive := geometricWalkEnergy_positive ρ S hS k ht
  have hq (v : V) : (‖A‖ / 2) * ‖(v : E)‖ ^ 2 ≤ ⟪A v, (v : E)⟫ :=
    (mul_le_mul_of_nonneg_right hcut (sq_nonneg _)).trans
      (compactHighSpace_quadratic_lower A hA.isSymmetric a v)
  have htr := (rank_mul_le_projectionTrace V A hq).trans
    (geometricWalkEnergy_retained_top_trace ρ S hS k ht ha.le)
  have hretained : (Module.finrank ℝ V : ℝ) * ‖A‖ / 2 ≤
      projectionTrace V (walkEnergyAt ρ S hS k 1) := by
    simpa only [mul_div_assoc] using htr
  exact orthogonalWalkGaussianInformation_rank_div_bound V b ρ S hS n k hm hK
    (geometricWalkEnergy_norm_pos ρ S hS k henergy ht) hnoise hprev hnext hD hretained hdefect

end Vtlean.Finitary
