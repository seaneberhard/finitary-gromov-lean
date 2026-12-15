import Vtlean.Finitary.EffectiveRank

/-!
# The actual walk restricted to the faithful coefficient space

The inclusion preserves the walk means, mean defect, and chosen effective-rank
shift. This lets the existing compression construction run in the faithful
space itself.
-/

namespace Vtlean.Finitary

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The evaluation vector as an element of the faithful coefficient space. -/
noncomputable def coefficientSeed (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E) : coefficientSpace ρ k :=
  ⟨k, seed_mem_coefficientSpace ρ k⟩

@[simp] theorem coefficientSeed_coe (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E) :
    (coefficientSeed ρ k : E) = k := rfl

@[simp] theorem coefficientRepresentation_coe (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (g : G) (v : coefficientSpace ρ k) :
    (coefficientRepresentation ρ k g v : E) = ρ g (v : E) := rfl

/-- The restricted evaluation-vector coefficient is the original function. -/
@[simp] theorem coefficientMap_coefficientSeed (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (v : coefficientSpace ρ k) (g : G) :
    coefficientMap (coefficientRepresentation ρ k) (coefficientSeed ρ k) v g =
      coefficientMap ρ k (v : E) g := rfl

@[simp] theorem orbitAverage_coefficient_coe (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (S : Finset G) (v : coefficientSpace ρ k) :
    (orbitAverage (coefficientRepresentation ρ k) S v : E) = orbitAverage ρ S (v : E) := by
  simp only [orbitAverage_apply, Submodule.coe_smul, Submodule.coe_sum, coefficientRepresentation_coe]

@[simp] theorem orbitAverage_pow_coefficient_coe (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (S : Finset G) (n : ℕ) (v : coefficientSpace ρ k) :
    ((orbitAverage (coefficientRepresentation ρ k) S ^ n) v : E) =
      (orbitAverage ρ S ^ n) (v : E) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        orbitAverage_coefficient_coe, ih]

@[simp] theorem walkBranchMean_coefficient_coe (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (S : Finset G) (n : ℕ) (v : coefficientSpace ρ k) (s : G) :
    (↑(walkBranchMean (coefficientRepresentation ρ k) S n v s) : E) =
      walkBranchMean ρ S n (v : E) s := by
  simp only [walkBranchMean, Submodule.coe_sub, coefficientRepresentation_coe,
    orbitAverage_pow_coefficient_coe]

/-- The normalized generator energy is unchanged by the faithful realization. -/
theorem coefficientSeed_energy (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E) (S : Finset G) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖coefficientRepresentation ρ k s (coefficientSeed ρ k) - coefficientSeed ρ k‖ ^ 2 =
    (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 := by
  rfl

/-- The actual drift norm is unchanged, including its sign convention. -/
theorem coefficientSeed_drift_norm (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E) (S : Finset G) :
    ‖orbitAverage (coefficientRepresentation ρ k) S (coefficientSeed ρ k) - coefficientSeed ρ k‖ =
      ‖orbitAverage ρ S k - k‖ := by
  change ‖((orbitAverage (coefficientRepresentation ρ k) S (coefficientSeed ρ k) -
    coefficientSeed ρ k : coefficientSpace ρ k) : E)‖ = _
  simp only [Submodule.coe_sub, orbitAverage_coefficient_coe, coefficientSeed_coe]

variable [CompleteSpace E] [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [CompleteSpace E] [DiscreteMeasurableSpace G] in
/-- The branch defect is the same integral of the same actual scalar function. -/
theorem walkMeanDefectEnergy_coefficient (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (S : Finset G) (hS : S.Nonempty) (v : coefficientSpace ρ k) (n : ℕ) :
    walkMeanDefectEnergy (coefficientRepresentation ρ k) S hS v n =
      walkMeanDefectEnergy ρ S hS (v : E) n := by
  unfold walkMeanDefectEnergy
  congr 1
  funext s
  change ‖((coefficientRepresentation ρ k s v - v -
    walkBranchMean (coefficientRepresentation ρ k) S n v s : coefficientSpace ρ k) : E)‖ ^ 2 = _
  simp only [Submodule.coe_sub, coefficientRepresentation_coe, walkBranchMean_coefficient_coe]

omit [CompleteSpace E] [DiscreteMeasurableSpace G] in
/-- In particular the actual shift used by compression is preserved exactly. -/
theorem effectiveRankShift_coefficient (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E)
    (S : Finset G) (hS : S.Nonempty) (v : coefficientSpace ρ k) (n : ℕ) (ε : ℝ) :
    effectiveRankShift (coefficientRepresentation ρ k) S hS v n ε =
      effectiveRankShift ρ S hS (v : E) n ε := by
  simp only [effectiveRankShift, walkMeanDefectEnergy_coefficient]

end Vtlean.Finitary
