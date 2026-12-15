import Vtlean.Finitary.BranchMomentInformation

/-! # Actual filtered-seed entropy increments in a geometric window

For a normalized filtered seed and geometric cutoff/window, the proved filter
bounds discharge the branch defect, drift, and adjacent covariance inputs.
Retained energy, leakage, and polar approximation are also derived internally.
The window, cutoff, gap, and scalar smallness conditions remain explicit.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {G E ι : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Fintype ι]

noncomputable local instance windowEntropyRealInner : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- One actual filtered seed and its geometric top space satisfy the rank
entropy increment from the listed scalar window and smallness inequalities.
There is no assumed directional entropy ceiling, mean-defect estimate, adjacent
covariance bound, retained trace, or polar approximation. -/
theorem filtered_geometricWindowGaussian_entropy_increment
    (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1)
    {t lo a K : ℝ} (ht : 2 ≤ t) (hlo : 1 ≤ lo) (ha : 0 < a) (hK : 0 < K)
    (hcut : ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖ / 2 ≤ a)
    [FiniteDimensional ℝ (compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t) a)]
    (b : OrthonormalBasis ι ℝ (compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t) a))
    (hgap : ∀ μ ∈ spectrum ℝ (geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t),
      ‖geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) t‖ ^ 2 / 64 ≤ |a - μ|)
    (hwindow : ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) lo‖ ≤
      K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (n : ℕ) (hn : 2 ≤ n) (hnlo : lo ≤ (n : ℝ))
    (hcovdrift : ((n + 1 : ℕ) : ℝ) * ε ≤ K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (hdrift : (n : ℝ) * ε ≤ 1)
    (hnoise : 1 ≤ ((n + 1 : ℕ) : ℝ) * K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (hsize : 2 * (S.card : ℝ) * (1 + (2 * (n : ℝ) ^ 2 * ε ^ 2 + ε)) ≤
      9 * ((n + 1 : ℕ) : ℝ) * K * ‖geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) t‖)
    (hdefectsmall : 2 * (n : ℝ) ^ 2 * ε ^ 2 + ε ≤
      (Module.finrank ℝ (compactHighSpace (geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) t) a) : ℝ) *
      ‖geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) t‖ / 8)
    (hleaksmall : 128 * Real.sqrt (S.card : ℝ) /
      (‖geometricWalkEnergy (realRepresentation ρ) S hS
        (lowPassOp (representationLaplacian ρ S) ε x) t‖ ^ 2 * Real.sqrt t) ≤ 1 / 2) :
    let k := lowPassOp (representationLaplacian ρ S) ε x
    let A := geometricWalkEnergy (realRepresentation ρ) S hS k t
    let V := compactHighSpace A a
    let δ := 128 * Real.sqrt (S.card : ℝ) / (‖A‖ ^ 2 * Real.sqrt t)
    orthogonalWalkGaussianEntropy V b (realRepresentation ρ) S hS (n + 1) k -
      orthogonalWalkGaussianEntropy V b (realRepresentation ρ) S hS n k ≥
      (Module.finrank ℝ V : ℝ) / (304 * ((n + 1 : ℕ) : ℝ) * K) -
        2 * δ * Real.sqrt (3 * (Module.finrank ℝ V : ℝ) * (n : ℝ)) := by
  let k := lowPassOp (representationLaplacian ρ S) ε x
  let A := geometricWalkEnergy (realRepresentation ρ) S hS k t
  let V := compactHighSpace A a
  let δ := 128 * Real.sqrt (S.card : ℝ) / (‖A‖ ^ 2 * Real.sqrt t)
  obtain ⟨hE, hξ⟩ := filtered_real_energy_and_drift ρ S hS hsym hε x henergy
  have hdefect := filtered_walkBranchMean_defect_bound ρ S hS hsym hε x henergy n
  have hnn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hsmalln := (mul_le_mul_of_nonneg_right hnn hε.le).trans hcovdrift
  have hprev := walkCovariance_norm_le_in_window_absorbed (realRepresentation ρ)
    S hS k hlo hK.le hwindow hξ hn hnlo hsmalln
  have hnext := walkCovariance_norm_le_in_window_absorbed (realRepresentation ρ)
    S hS k hlo hK.le hwindow hξ (show 2 ≤ n + 1 by omega) (hnlo.trans hnn) hcovdrift
  have hscale : 0 ≤ 9 * K * ‖A‖ := by positivity
  have hprev' : ‖walkCovariance (realRepresentation ρ) S hS n k‖ ≤
      9 * ((n + 1 : ℕ) : ℝ) * K * ‖A‖ := by
    have h := mul_le_mul_of_nonneg_right hnn hscale
    nlinarith
  have hdrift' : (n : ℝ) * ‖orbitAverage (realRepresentation ρ) S k - k‖ ^ 2 ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  have hA : A.IsPositive := geometricWalkEnergy_positive (realRepresentation ρ) S hS k
    (by linarith : 1 ≤ t)
  have hq (v : V) : (‖A‖ / 2) * ‖(v : E)‖ ^ 2 ≤ ⟪A v, (v : E)⟫ :=
    (mul_le_mul_of_nonneg_right hcut (sq_nonneg _)).trans
      (compactHighSpace_quadratic_lower A hA.isSymmetric a v)
  have htr := (rank_mul_le_projectionTrace V A hq).trans
    (geometricWalkEnergy_retained_top_trace (realRepresentation ρ) S hS k
      (by linarith : 1 ≤ t) ha.le)
  have hretained : (Module.finrank ℝ V : ℝ) * ‖A‖ / 2 ≤
      projectionTrace V (walkEnergyAt (realRepresentation ρ) S hS k 1) := by
    simpa only [mul_div_assoc] using htr
  have hdefectsmall' : 2 * (n : ℝ) ^ 2 * ε ^ 2 + ε ≤
      projectionTrace V (walkEnergyAt (realRepresentation ρ) S hS k 1) / 4 := by linarith
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hleak (s : G) (hs : s ∈ S) :
      ‖projectionLeakage V (realRepresentation ρ s : E →L[ℝ] E)‖ ≤ δ :=
    geometricWalkEnergy_top_leakage_norm_le (realRepresentation ρ) S hS k hE ht ha hgap hs
  exact orthogonalWalkGaussian_entropy_increment_of_seed_defect V b (realRepresentation ρ)
    S hS hsym n k hE hδ hleaksmall hleak hdrift' (by positivity : 0 < ((n + 1 : ℕ) : ℝ))
    hK (geometricWalkEnergy_norm_pos (realRepresentation ρ) S hS k hE (by linarith : 1 ≤ t))
    hnoise hprev' hnext hsize hdefect hdefectsmall' hretained

end Vtlean.Finitary
