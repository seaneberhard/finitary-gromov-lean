import Vtlean.Finitary.GeometricTrace
import Vtlean.Finitary.GeometricCesaro

/-! # Trace one through finite compressions

The positive trace is expressed as the supremum of traces of finite-dimensional
orthogonal compressions. We prove that this supremum is exactly one for the
actual normalized geometric covariance. This does not identify it with a
separate trace-class library definition or assert trace-norm convergence.
-/

namespace Vtlean.Finitary

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The set of traces captured by actual finite-dimensional subspaces. -/
def finiteCompressionTraces (A : E →L[ℝ] E) : Set ℝ :=
  {r | ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U, projectionTrace U A = r}

omit [CompleteSpace E] in
theorem finiteCompressionTraces_nonempty (A : E →L[ℝ] E) :
    (finiteCompressionTraces A).Nonempty :=
  ⟨projectionTrace (⊥ : Submodule ℝ E) A, ⊥, inferInstance, rfl⟩

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

noncomputable def geometricEnergyPartial (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (t : ℝ) (n : ℕ) : E →L[ℝ] E :=
  ∑ i ∈ Finset.range n, (t⁻¹ * (1 - t⁻¹) ^ i) •
    (energyAveraging ρ S ^ i) (walkEnergyAt ρ S hS k 1)

theorem geometricEnergyPartial_finiteDimensional_range
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E) (t : ℝ) (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (geometricEnergyPartial ρ S hS k t n).toLinearMap) :=
  finiteDimensional_range_sum _ _ (fun i _ => finiteDimensional_range_smul _
    (energyIterate_finiteDimensional_range ρ S hS k i) _)

theorem geometricEnergyPartial_trace
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) (t : ℝ) (n : ℕ) :
    finiteRankTrace (geometricEnergyPartial ρ S hS k t n) =
      ∑ i ∈ Finset.range n, t⁻¹ * (1 - t⁻¹) ^ i := by
  rw [geometricEnergyPartial, finiteRankTrace_sum _ _ (fun i _ =>
    finiteDimensional_range_smul _ (energyIterate_finiteDimensional_range ρ S hS k i) _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [finiteRankTrace_smul _ (energyIterate_finiteDimensional_range ρ S hS k i),
    energyIterate_trace_one ρ S hS k henergy i, mul_one]

theorem geometricEnergyPartial_le
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    geometricEnergyPartial ρ S hS k t n ≤ geometricWalkEnergy ρ S hS k t := by
  have hdiscount := (geometricTimeAverage_discount_bounds ht).1
  exact positiveSeries_partial_le (fun i => (energyIterate_positive ρ S hS k i).smul_of_nonneg
    (by positivity : 0 ≤ t⁻¹ * (1 - t⁻¹) ^ i)) (geometricWalkEnergy_hasSum ρ S hS k ht) n

/-- The geometric covariance has positive trace exactly one, expressed using
all finite-dimensional orthogonal compressions. -/
theorem geometricWalkEnergy_traceMass_one
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 ≤ t) :
    sSup (finiteCompressionTraces (geometricWalkEnergy ρ S hS k t)) = 1 := by
  let A := geometricWalkEnergy ρ S hS k t
  have hbound : ∀ r ∈ finiteCompressionTraces A, r ≤ 1 := by
    rintro r ⟨U, hU, rfl⟩
    exact (geometricWalkEnergy_projectionTrace_bounds ρ S hS k henergy U ht).2
  have hbdd : BddAbove (finiteCompressionTraces A) := ⟨1, hbound⟩
  apply le_antisymm (csSup_le (finiteCompressionTraces_nonempty A) hbound)
  apply le_of_tendsto (geometric_weights_hasSum ht).tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro n
  let P := geometricEnergyPartial ρ S hS k t n
  let U := LinearMap.range P.toLinearMap
  have hU : FiniteDimensional ℝ U := geometricEnergyPartial_finiteDimensional_range ρ S hS k t n
  have htrace : projectionTrace U P = ∑ i ∈ Finset.range n, t⁻¹ * (1 - t⁻¹) ^ i := by
    rw [projectionTrace_eq_finiteRankTrace_of_range_le U P le_rfl]
    exact geometricEnergyPartial_trace ρ S hS k henergy t n
  rw [← htrace]
  apply (projectionTrace_mono U (geometricEnergyPartial_le ρ S hS k ht n)).trans
  exact le_csSup hbdd ⟨U, hU, rfl⟩

end Vtlean.Finitary
