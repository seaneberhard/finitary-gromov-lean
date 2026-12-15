import Vtlean.Finitary.CompactTopTrace
import Vtlean.Finitary.CompactLeakage
import Vtlean.Finitary.GeometricFiniteTest

/-! # The geometric resolvent top space, including generator leakage

The selected spectral space has the dimension, retained-energy, and leakage
bounds simultaneously. The ambient Hilbert space may be infinite dimensional.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The gap and actual finite-test commutator estimate bound squared
Hilbert–Schmidt leakage for every generator. -/
theorem geometricWalkEnergy_top_leakage_square_le
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t a : ℝ} (ht : 2 ≤ t) (ha : 0 < a)
    [FiniteDimensional ℝ (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)]
    (hgap : ∀ μ ∈ spectrum ℝ (geometricWalkEnergy ρ S hS k t),
      ‖geometricWalkEnergy ρ S hS k t‖ ^ 2 / 64 ≤ |a - μ|)
    {s : G} (hs : s ∈ S) :
    (‖geometricWalkEnergy ρ S hS k t‖ ^ 2 / 64) ^ 2 *
      projectionLeakageSquare (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)
        (ρ s).toContinuousLinearEquiv.toContinuousLinearMap ≤ 4 * S.card / t := by
  have ht1 : 1 ≤ t := by linarith
  apply compactHighSpace_projectionLeakageSquare_le _ _
    (geometricWalkEnergy_positive ρ S hS k ht1)
    (geometricWalkEnergy_compact ρ S hS k ht1) ha (by positivity) hgap
  intro v hv
  exact geometricWalkEnergy_commutator_finiteTest_le ρ S hS k henergy ht hs v hv

/-- Explicit manuscript-scale leakage: the absolute constant can be `128`. -/
theorem geometricWalkEnergy_top_leakage_norm_le
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t a : ℝ} (ht : 2 ≤ t) (ha : 0 < a)
    [FiniteDimensional ℝ (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)]
    (hgap : ∀ μ ∈ spectrum ℝ (geometricWalkEnergy ρ S hS k t),
      ‖geometricWalkEnergy ρ S hS k t‖ ^ 2 / 64 ≤ |a - μ|)
    {s : G} (hs : s ∈ S) :
    ‖projectionLeakage (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)
        (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      128 * Real.sqrt (S.card : ℝ) /
        (‖geometricWalkEnergy ρ S hS k t‖ ^ 2 * Real.sqrt t) := by
  let A := geometricWalkEnergy ρ S hS k t
  let U := compactHighSpace A a
  let L := projectionLeakage U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap
  have h := (mul_le_mul_of_nonneg_left (projectionLeakage_norm_sq_le U
    (ρ s).toContinuousLinearEquiv.toContinuousLinearMap)
    (sq_nonneg (‖A‖ ^ 2 / 64))).trans
      (geometricWalkEnergy_top_leakage_square_le ρ S hS k henergy ht ha hgap hs)
  change (‖A‖ ^ 2 / 64) ^ 2 * ‖L‖ ^ 2 ≤ 4 * S.card / t at h
  have ht0 : 0 < t := by linarith
  have hn : 0 < ‖A‖ := geometricWalkEnergy_norm_pos ρ S hS k henergy (by linarith)
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hmul := (le_div_iff₀ ht0).mp h
  have hsq : (‖A‖ ^ 2 * Real.sqrt t * ‖L‖) ^ 2 ≤
      (128 * Real.sqrt (S.card : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht0.le,
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S.card)]
    nlinarith only [hmul]
  have hlin := (sq_le_sq₀ (by positivity : 0 ≤ ‖A‖ ^ 2 * Real.sqrt t * ‖L‖)
    (by positivity : 0 ≤ 128 * Real.sqrt (S.card : ℝ))).mp hsq
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hn) hsqrt)).mpr
  change ‖L‖ * (‖A‖ ^ 2 * Real.sqrt t) ≤ _
  simpa only [mul_comm ‖L‖] using hlin

/-- The actual resolvent top space satisfies all three quantitative conclusions
of the manuscript's resolvent lemma, for the same projection. -/
theorem geometricWalkEnergy_exists_top_space
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 2 ≤ t) :
    let A := geometricWalkEnergy ρ S hS k t
    ∃ h ∈ Set.Icc (‖A‖ / 2) (3 * ‖A‖ / 4),
      (∀ μ ∈ spectrum ℝ A, ‖A‖ ^ 2 / 64 ≤ |h - μ|) ∧
      ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
        U = compactHighSpace A h ∧ A * U.starProjection = U.starProjection * A ∧
        (1 : ℕ) ≤ Module.finrank ℝ U ∧ (Module.finrank ℝ U : ℝ) ≤ 2 / ‖A‖ ∧
        projectionTrace U A ≤ projectionTrace U (walkEnergyAt ρ S hS k 1) ∧
        (Module.finrank ℝ U : ℝ) * ‖A‖ / 2 ≤ projectionTrace U A ∧
        (∀ s ∈ S, ‖projectionLeakage U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
          128 * Real.sqrt (S.card : ℝ) / (‖A‖ ^ 2 * Real.sqrt t)) := by
  have ht1 : 1 ≤ t := by linarith
  obtain ⟨h, hh, hgap, U, hU, hUeq, hcomm, hdim, hbound, hret, hlo⟩ :=
    geometricWalkEnergy_exists_top_retained ρ S hS k henergy ht1
  refine ⟨h, hh, hgap, U, hU, hUeq, hcomm, hdim, hbound, hret, hlo, ?_⟩
  intro s hs
  have hn := geometricWalkEnergy_norm_pos ρ S hS k henergy ht1
  have hh0 : 0 < h := by linarith [hh.1]
  subst U
  exact geometricWalkEnergy_top_leakage_norm_le ρ S hS k henergy ht hh0 hgap hs

end Vtlean.Finitary
