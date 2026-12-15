import Vtlean.Finitary.SpectralCompression
import Vtlean.Finitary.CoordinateVariance

/-!
# Projection traces and retained generator energy

These endpoints connect spectral compression to the finite orthonormal
coordinate interface. Control of projection movement is still separate.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A projection onto a finite subspace has precisely that finite range. -/
theorem starProjection_finiteDimensional_range (U : Submodule ℝ E) [FiniteDimensional ℝ U] :
    FiniteDimensional ℝ (LinearMap.range U.starProjection.toLinearMap) := by
  rw [Submodule.range_starProjection]
  infer_instance

omit [CompleteSpace E] in
/-- The trace captured by a projection equals the energy in any orthonormal basis. -/
theorem starProjection_trace_eq_coordinateEnergy {ι : Type*} [Fintype ι]
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (b : OrthonormalBasis ι ℝ U)
    (B : E →L[ℝ] E) (hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap)) :
    finiteRankTrace (U.starProjection * B) = coordinateEnergy (fun j => (b j : E)) B := by
  rw [finiteRankTrace_mul_comm _ B (starProjection_finiteDimensional_range U) hB,
    b.starProjection_eq_sum_rankOne, Finset.mul_sum]
  rw [finiteRankTrace_sum _ _ (fun j _ => finiteDimensional_range_mul_right _ _
    (rankOne_finiteDimensional_range _ _))]
  simp only [finiteRankTrace_mul_rankOne, coordinateEnergy, real_inner_comm]

omit [CompleteSpace E] in
/-- Complementary projection traces add to the total finite-rank trace. -/
theorem starProjection_trace_add_complement (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (B : E →L[ℝ] E) (hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap)) :
    finiteRankTrace (U.starProjection * B) + finiteRankTrace ((1 - U.starProjection) * B) =
      finiteRankTrace B := by
  rw [sub_mul, one_mul, finiteRankTrace_sub B _ hB (finiteDimensional_range_mul_right _ B hB)]
  ring

omit [CompleteSpace E] in
/-- Strict retention forces the compressed space to be nonzero. -/
theorem finrank_pos_of_complement_trace_lt (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (B : E →L[ℝ] E)
    (h : finiteRankTrace ((1 - U.starProjection) * B) < finiteRankTrace B) :
    0 < Module.finrank ℝ U := by
  by_contra hn
  have hz : Module.finrank ℝ U = 0 := by omega
  have hU : U = ⊥ := Submodule.finrank_eq_zero.mp hz
  subst U
  simp only [Submodule.starProjection_bot, sub_zero, one_mul] at h
  exact (lt_irrefl _ h)

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [DecidableEq G]

/-- The actual energy and explicit regularization produce a nonzero finite
orthogonal compression with the manuscript's dimension and retained-energy bounds.
This theorem does not assert projection movement under the generators. -/
theorem exists_walk_compression_retained_energy (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2)
    (hsmall : (S.card : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ 1 / 2)
    (hscale : effectiveRankShift ρ S hS k n ε *
      max (((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n)) 1 ≤
        1 / 1000) :
    ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
      averagedWalkEnergy ρ S hS k (n + 1) * U.starProjection =
        U.starProjection * averagedWalkEnergy ρ S hS k (n + 1) ∧
      0 < Module.finrank ℝ U ∧
      (Module.finrank ℝ U : ℝ) ≤ 1000 *
        max (((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n)) 1 ∧
      finiteRankTrace ((1 - U.starProjection) * walkEnergyAt ρ S hS k 1) ≤ 1 / 10 ∧
      9 / 10 ≤ finiteRankTrace (U.starProjection * walkEnergyAt ρ S hS k 1) := by
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  have hθ := effectiveRankShift_pos ρ S hS k n hε
  have hη : 0 < max (((n + 1 : ℕ) : ℝ) *
      (generatorEntropy S hS (n + 1) - generatorEntropy S hS n)) (1 : ℝ) :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have heq : pmfSecondMoment (PMF.uniformOfFinset S hS) (fun s => ρ s k - k) =
      walkEnergyAt ρ S hS k 1 := by simp [walkEnergyAt]
  have hrank := effectiveRankShift_trace_bound ρ S hS hsym h1 hgen k n henergy hξ hsmall
  obtain ⟨U, hU, hcomm, hdim, hlost⟩ := exists_secondMoment_compression_mass
    (averagedWalkEnergy ρ S hS k (n + 1)) (averagedWalkEnergy_positive ρ S hS k (n + 1))
    (averagedWalkEnergy_finiteDimensional_range ρ S hS k (n + 1))
    (averagedWalkEnergy_trace_one ρ S hS k henergy (Nat.succ_pos n))
    (PMF.uniformOfFinset S hS) (by simp) (fun s => ρ s k - k) hθ hη hscale
    (by rw [heq]; exact hrank)
  rw [heq] at hlost
  have htotal := walkEnergyAt_trace_one ρ S hS k henergy 1
  have hretain := starProjection_trace_add_complement U _ (walkEnergyAt_finiteDimensional_range ρ S hS k 1)
  rw [htotal] at hretain
  refine ⟨U, hU, hcomm, ?_, hdim, hlost, ?_⟩
  · apply finrank_pos_of_complement_trace_lt U (walkEnergyAt ρ S hS k 1)
    rw [htotal]
    linarith
  · linarith

end Vtlean.Finitary
