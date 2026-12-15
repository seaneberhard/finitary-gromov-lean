import Vtlean.Finitary.EffectiveRank

/-!
# Quantitative effective rank for the actual filtered seed

Restriction of scalars preserves the walk averages and their powers. This
connects the complex functional-calculus seed to the real covariance operators.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {G E : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable local instance effectiveRankRealInner : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] [CompleteSpace E] in
theorem orbitAverage_realRepresentation_apply (ρ : G →* E ≃ₗᵢ[ℂ] E)
    (S : Finset G) (x : E) :
    orbitAverage (realRepresentation ρ) S x = orbitAverage ρ S x := by
  simp only [orbitAverage_apply, realRepresentation_apply]

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] [CompleteSpace E] in
theorem orbitAverage_realRepresentation_pow_apply (ρ : G →* E ≃ₗᵢ[ℂ] E)
    (S : Finset G) (n : ℕ) (x : E) :
    (orbitAverage (realRepresentation ρ) S ^ n) x = (orbitAverage ρ S ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
        orbitAverage_realRepresentation_apply]

/-- The real branch mean is the actual complex walk expectation of the same vector. -/
theorem walkBranchMean_realRepresentation (ρ : G →* E ≃ₗᵢ[ℂ] E)
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E) (s : G) :
    walkBranchMean (realRepresentation ρ) S n k s =
      ∫ g, centeredOrbit ρ S hS (n + 1) k g ∂(generatorWalk S hS n s).toMeasure := by
  rw [centeredOrbit_branch_mean]
  simp only [walkBranchMean, realRepresentation_apply, orbitAverage_realRepresentation_pow_apply]

/-- No defect hypothesis is needed: the upper cutoff proves the bound. -/
theorem filtered_walkMeanDefectEnergy_le (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1) (n : ℕ) :
    walkMeanDefectEnergy (realRepresentation ρ) S hS
      (lowPassOp (representationLaplacian ρ S) ε x) n ≤ 2 * (n : ℝ) ^ 2 * ε ^ 2 + ε := by
  simpa only [walkMeanDefectEnergy, walkBranchMean_realRepresentation ρ S hS,
    realRepresentation_apply] using filtered_walk_mean_defect_bound ρ S hS hsym hε x henergy n

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- The normalized complex filter has normalized generator energy and small real drift. -/
theorem filtered_real_energy_and_drift (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1) :
    let k := lowPassOp (representationLaplacian ρ S) ε x
    (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖realRepresentation ρ s k - k‖ ^ 2 = 1 ∧
      ‖orbitAverage (realRepresentation ρ) S k - k‖ ^ 2 ≤ ε / 2 := by
  dsimp only
  constructor
  · rw [seed_energy_identity _ _ hS, ← representationLaplacian_apply, real_inner_eq_re_inner ℂ]
    exact henergy
  · rw [orbitAverage_realRepresentation_apply, orbitAverage_eq_one_sub_laplacian]
    simp only [sub_apply, one_apply_eq_self, sub_sub_cancel_left, norm_neg]
    have h := lowPassOp_laplacian_le (representationLaplacian ρ S) hε
      (representationLaplacian_nonneg ρ S hS hsym) x
    nlinarith [henergy]

variable [DecidableEq G]

/-- The chosen shift is positive, quantitatively bounded, and proves effective rank
for the actual normalized filtered seed and the actual entropy increment. -/
theorem filtered_effectiveRank (ρ : G →* E ≃ₗᵢ[ℂ] E) (S : Finset G)
    (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {ε : ℝ} (hε : 0 < ε) (x : E)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1) (n : ℕ)
    (hsmall : (S.card : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ 1 / 2) :
    let k := lowPassOp (representationLaplacian ρ S) ε x
    let θ := effectiveRankShift (realRepresentation ρ) S hS k n ε
    0 < θ ∧
      θ ≤ Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) +
        2 * ((n + 1 : ℕ) : ℝ) * ε + 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * ε ^ 2 ∧
      finiteRankTrace (positiveResolvent
          (averagedWalkEnergy (realRepresentation ρ) S hS k (n + 1)) θ *
          walkEnergyAt (realRepresentation ρ) S hS k 1) ≤
        14 * max (((n + 1 : ℕ) : ℝ) *
          (generatorEntropy S hS (n + 1) - generatorEntropy S hS n)) 1 := by
  dsimp only
  obtain ⟨hE, hξ⟩ := filtered_real_energy_and_drift ρ S hS hsym hε x henergy
  refine ⟨effectiveRankShift_pos _ S hS _ n hε.le, ?_, ?_⟩
  · exact effectiveRankShift_le_of_defect_bound _ S hS _ n hε.le
      (filtered_walkMeanDefectEnergy_le ρ S hS hsym hε x henergy n)
  · exact effectiveRankShift_trace_bound _ S hS hsym h1 hgen _ n hE hξ hsmall

end Vtlean.Finitary
