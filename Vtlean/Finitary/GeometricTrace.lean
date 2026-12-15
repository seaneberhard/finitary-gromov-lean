import Vtlean.Finitary.GeometricCovariance
import Vtlean.Finitary.CompressionEnergy
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Finite-compression traces of the geometric covariance

Every trace below is a trace of an actual finite-rank compression. No
finite-rank assumption is made on the geometric covariance itself.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A finite diagonal sum is a continuous linear functional on bounded operators. -/
noncomputable def coordinateEnergyCLM {ι : Type*} [Fintype ι] (b : ι → E) :
    (E →L[ℝ] E) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E (b i))

omit [CompleteSpace E] in
@[simp] theorem coordinateEnergyCLM_apply {ι : Type*} [Fintype ι]
    (b : ι → E) (A : E →L[ℝ] E) : coordinateEnergyCLM b A = coordinateEnergy b A := by
  simp [coordinateEnergyCLM, coordinateEnergy, real_inner_comm]

/-- Compression trace is continuous in the ambient operator norm. -/
noncomputable def projectionTrace (U : Submodule ℝ E) [FiniteDimensional ℝ U] :
    (E →L[ℝ] E) →L[ℝ] ℝ :=
  coordinateEnergyCLM (fun i => ((stdOrthonormalBasis ℝ U) i : E))

omit [CompleteSpace E] in
theorem starProjection_trace_eq_coordinateEnergy_general {ι : Type*} [Fintype ι]
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (b : OrthonormalBasis ι ℝ U)
    (A : E →L[ℝ] E) :
    finiteRankTrace (U.starProjection * A) = coordinateEnergy (fun i => (b i : E)) A := by
  have hr : LinearMap.range (U.starProjection * A).toLinearMap ≤ U := by
    rintro _ ⟨x, rfl⟩
    exact U.starProjection_apply_mem (A x)
  rw [finiteRankTrace_eq_sum_inner _ U hr b]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪U.starProjection (A (b i)), (b i : E)⟫_ℝ = ⟪A (b i), (b i : E)⟫_ℝ
  have h := U.starProjection_inner_eq_zero (A (b i)) (b i) (b i).property
  rw [inner_sub_left] at h
  linarith

omit [CompleteSpace E] in
theorem projectionTrace_eq_trace (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (A : E →L[ℝ] E) : projectionTrace U A = finiteRankTrace (U.starProjection * A) := by
  simpa only [projectionTrace, coordinateEnergyCLM_apply] using
    (starProjection_trace_eq_coordinateEnergy_general U (stdOrthonormalBasis ℝ U) A).symm

omit [CompleteSpace E] in
theorem projectionTrace_nonneg (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    {A : E →L[ℝ] E} (hA : A.IsPositive) : 0 ≤ projectionTrace U A := by
  change 0 ≤ coordinateEnergyCLM _ A
  rw [coordinateEnergyCLM_apply]
  exact Finset.sum_nonneg fun i _ => hA.inner_nonneg_left _

omit [CompleteSpace E] in
theorem projectionTrace_mono (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    {A B : E →L[ℝ] E} (hAB : A ≤ B) : projectionTrace U A ≤ projectionTrace U B := by
  have h := projectionTrace_nonneg U (ContinuousLinearMap.le_def.mp hAB)
  rw [map_sub] at h
  linarith

theorem projectionTrace_le_finiteRankTrace (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (A : E →L[ℝ] E) (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (hpos : A.IsPositive) : projectionTrace U A ≤ finiteRankTrace A := by
  rw [projectionTrace_eq_trace]
  have hp : U.starProjection.IsPositive :=
    ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_starProjection (U := U))
  have hb := (finiteRankTrace_mul_bounds U.starProjection A
    (starProjection_finiteDimensional_range U) hA hp hpos).2
  have htr := finiteRankTrace_nonneg A hA hpos
  have hnorm : ‖U.starProjection‖ ≤ 1 := U.starProjection_norm_le
  nlinarith

omit [CompleteSpace E] in
theorem projectionTrace_eq_finiteRankTrace_of_range_le
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (A : E →L[ℝ] E)
    (hA : LinearMap.range A.toLinearMap ≤ U) : projectionTrace U A = finiteRankTrace A := by
  rw [projectionTrace_eq_trace]
  congr 1
  ext x
  exact U.starProjection_eq_self_iff.mpr (hA ⟨x, rfl⟩)

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

theorem energyIterate_finiteDimensional_range (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range
      ((energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1)).toLinearMap) := by
  rw [← expected_walkEnergyAt ρ S hS k n]
  exact pmfIntegral_finiteDimensional_range _ (generatorWalk_support_finite S hS n 1) _
    (walkEnergyAt_finiteDimensional_range ρ S hS k)

theorem energyIterate_positive (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ) :
    ((energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1)).IsPositive := by
  rw [← expected_walkEnergyAt ρ S hS k n]
  exact pmfIntegral_positive _ (generatorWalk_support_finite S hS n 1) _
    (walkEnergyAt_positive ρ S hS k)

theorem energyIterate_trace_one (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) (n : ℕ) :
    finiteRankTrace ((energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1)) = 1 := by
  rw [← expected_walkEnergyAt ρ S hS k n]
  rw [finiteRankTrace_integral _ (generatorWalk_support_finite S hS n 1) _
    (walkEnergyAt_finiteDimensional_range ρ S hS k)]
  simp [walkEnergyAt_trace_one ρ S hS k henergy]

omit [DiscreteMeasurableSpace G] in
theorem geometricWalkEnergy_projectionTrace_hasSum
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] {t : ℝ} (ht : 1 ≤ t) :
    HasSum (fun n : ℕ => (t⁻¹ * (1 - t⁻¹) ^ n) *
      projectionTrace U ((energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1)))
      (projectionTrace U (geometricWalkEnergy ρ S hS k t)) := by
  simpa only [map_smul, smul_eq_mul] using
    (projectionTrace U).hasSum (geometricWalkEnergy_hasSum ρ S hS k ht)

theorem geometric_weights_hasSum {t : ℝ} (ht : 1 ≤ t) :
    HasSum (fun n : ℕ => t⁻¹ * (1 - t⁻¹) ^ n) 1 := by
  obtain ⟨ha, ha1⟩ := geometricTimeAverage_discount_bounds ht
  have ht0 : t ≠ 0 := by linarith
  simpa only [sub_sub_cancel, inv_inv, smul_eq_mul, inv_mul_cancel₀ ht0] using
    (hasSum_geometric_of_lt_one ha ha1).const_smul t⁻¹

theorem geometricWalkEnergy_projectionTrace_bounds
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ projectionTrace U (geometricWalkEnergy ρ S hS k t) ∧
      projectionTrace U (geometricWalkEnergy ρ S hS k t) ≤ 1 := by
  refine ⟨projectionTrace_nonneg U (geometricWalkEnergy_positive ρ S hS k ht), ?_⟩
  apply hasSum_le _ (geometricWalkEnergy_projectionTrace_hasSum ρ S hS k U ht)
    (geometric_weights_hasSum ht)
  intro n
  have h := projectionTrace_le_finiteRankTrace U _
    (energyIterate_finiteDimensional_range ρ S hS k n) (energyIterate_positive ρ S hS k n)
  rw [energyIterate_trace_one ρ S hS k henergy n] at h
  have hdiscount := (geometricTimeAverage_discount_bounds ht).1
  have hweight : 0 ≤ t⁻¹ * (1 - t⁻¹) ^ n := by positivity
  simpa using mul_le_mul_of_nonneg_left h hweight

omit [CompleteSpace E] in
/-- A quadratic lower bound on a finite subspace forces a corresponding
lower bound on its compression trace. -/
theorem rank_mul_le_projectionTrace (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (A : E →L[ℝ] E) {α : ℝ}
    (hlo : ∀ v : U, α * ‖(v : E)‖ ^ 2 ≤ ⟪A v, (v : E)⟫_ℝ) :
    (Module.finrank ℝ U : ℝ) * α ≤ projectionTrace U A := by
  let b := stdOrthonormalBasis ℝ U
  change (Module.finrank ℝ U : ℝ) * α ≤ coordinateEnergyCLM (fun i => (b i : E)) A
  rw [coordinateEnergyCLM_apply]
  calc
    (Module.finrank ℝ U : ℝ) * α = ∑ _i : Fin (Module.finrank ℝ U), α := by simp
    _ ≤ coordinateEnergy (fun i => (b i : E)) A := by
      apply Finset.sum_le_sum
      intro i _
      have h := hlo (b i)
      have hn : ‖(b i : E)‖ = 1 := b.norm_eq_one i
      simpa only [hn, one_pow, mul_one] using h

/-- The paper's dimension estimate once a top subspace has been selected.
Selecting that spectral subspace remains a separate theorem. -/
theorem geometricWalkEnergy_top_rank_bound
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] {t lam : ℝ} (ht : 1 ≤ t) (hlam : 0 < lam)
    (hlo : ∀ v : U, (lam / 2) * ‖(v : E)‖ ^ 2 ≤
      ⟪geometricWalkEnergy ρ S hS k t v, (v : E)⟫_ℝ) :
    (Module.finrank ℝ U : ℝ) ≤ 2 / lam := by
  have hlow := rank_mul_le_projectionTrace U _ hlo
  have hhigh := (geometricWalkEnergy_projectionTrace_bounds ρ S hS k henergy U ht).2
  apply (le_div_iff₀ hlam).mpr
  nlinarith

end Vtlean.Finitary
