import Vtlean.Finitary.GeometricTraceMass
import Vtlean.Finitary.ProjectionMovement

/-! # Conjugation displacement of the geometric covariance

Finite geometric sums satisfy a resolvent identity with a positive terminal
correction. Their Hilbert–Schmidt estimates pass to finite test subspaces in
the operator-norm limit; no finite-rank assumption on the limit is made.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

theorem geometricEnergyPartial_positive (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    (geometricEnergyPartial ρ S hS k t n).IsPositive := by
  have ha := (geometricTimeAverage_discount_bounds ht).1
  exact ContinuousLinearMap.isPositive_sum _ (fun i _ =>
    (energyIterate_positive ρ S hS k i).smul_of_nonneg (by positivity))

theorem geometricEnergyPartial_trace_le_one (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    finiteRankTrace (geometricEnergyPartial ρ S hS k t n) ≤ 1 := by
  let P := geometricEnergyPartial ρ S hS k t n
  let U := LinearMap.range P.toLinearMap
  have : FiniteDimensional ℝ U := geometricEnergyPartial_finiteDimensional_range ρ S hS k t n
  rw [← projectionTrace_eq_finiteRankTrace_of_range_le U P le_rfl]
  exact (projectionTrace_mono U (geometricEnergyPartial_le ρ S hS k ht n)).trans
    (geometricWalkEnergy_projectionTrace_bounds ρ S hS k henergy U ht).2

theorem geometricEnergyPartial_norm_le_one (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    ‖geometricEnergyPartial ρ S hS k t n‖ ≤ 1 := by
  exact (positive_norm_le_finiteRankTrace _
    (geometricEnergyPartial_finiteDimensional_range ρ S hS k t n)
    (geometricEnergyPartial_positive ρ S hS k ht n)).trans
      (geometricEnergyPartial_trace_le_one ρ S hS k henergy ht n)

omit [DiscreteMeasurableSpace G] in
/-- The terminal correction in a finite geometric resolvent is explicit. -/
theorem geometricEnergyPartial_resolvent (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    t • geometricEnergyPartial ρ S hS k t n -
      (t - 1) • energyAveraging ρ S (geometricEnergyPartial ρ S hS k t n) =
    walkEnergyAt ρ S hS k 1 -
      (1 - t⁻¹) ^ n • (energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1) := by
  induction n with
  | zero => simp [geometricEnergyPartial]
  | succ n ih =>
    have hc : t * (t⁻¹ * (1 - t⁻¹) ^ n) = (1 - t⁻¹) ^ n := by
      rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
    have hd : (t - 1) * (t⁻¹ * (1 - t⁻¹) ^ n) = (1 - t⁻¹) ^ (n + 1) := by
      rw [pow_succ]
      field_simp
    simp only [geometricEnergyPartial, Finset.sum_range_succ] at ih ⊢
    rw [map_add, map_smul, smul_add, smul_add, smul_smul, smul_smul, hc, hd,
      pow_succ' (energyAveraging ρ S), mul_apply_eq_comp]
    have h := congrArg (fun D : E →L[ℝ] E => D +
      (1 - t⁻¹) ^ n • (energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1) -
      (1 - t⁻¹) ^ (n + 1) • energyAveraging ρ S
        ((energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1))) ih
    convert h using 1 <;> abel

/-- Finite geometric sums obey the same uniform displacement bound as the limit. -/
theorem geometricEnergyPartial_hilbertSchmidt_invariance (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 < t) (n : ℕ) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      finiteRankSquare (operatorConjugation (ρ s) (geometricEnergyPartial ρ S hS k t n) -
        geometricEnergyPartial ρ S hS k t n) ≤ 2 / (t - 1) := by
  let P := geometricEnergyPartial ρ S hS k t n
  let B := walkEnergyAt ρ S hS k 1
  let C := (1 - t⁻¹) ^ n • (energyAveraging ρ S ^ n) B
  have hP := geometricEnergyPartial_finiteDimensional_range ρ S hS k t n
  have hpP := geometricEnergyPartial_positive ρ S hS k ht.le n
  have hB := walkEnergyAt_finiteDimensional_range ρ S hS k 1
  have hpB := walkEnergyAt_positive ρ S hS k 1
  have hC : FiniteDimensional ℝ (LinearMap.range C.toLinearMap) :=
    finiteDimensional_range_smul _ (energyIterate_finiteDimensional_range ρ S hS k n) _
  have hpC : C.IsPositive := by
    have ha := (geometricTimeAverage_discount_bounds ht.le).1
    exact (energyIterate_positive ρ S hS k n).smul_of_nonneg (by positivity)
  have hPB : finiteRankTrace (P * B) ≤ 1 := by
    have h := (finiteRankTrace_mul_bounds P B hP hB hpP hpB).2
    rw [walkEnergyAt_trace_one ρ S hS k henergy 1, mul_one] at h
    exact h.trans (geometricEnergyPartial_norm_le_one ρ S hS k henergy ht.le n)
  have hPC := (finiteRankTrace_mul_bounds P C hP hC hpP hpC).1
  have hPP := finiteRankSquare_nonneg P hP hpP.isSymmetric
  have hres : (t - 1) • (P - energyAveraging ρ S P) = B - P - C := by
    have h := geometricEnergyPartial_resolvent ρ S hS k (by linarith : t ≠ 0) n
    change t • P - (t - 1) • energyAveraging ρ S P = B - C at h
    rw [smul_sub, sub_smul, one_smul]
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    abel
  have hdisp : P - energyAveraging ρ S P = (t - 1)⁻¹ • (B - P - C) := by
    rw [← hres, smul_smul, inv_mul_cancel₀ (by linarith : t - 1 ≠ 0), one_smul]
  rw [average_conjugation_square_eq ρ S hS P hP, hdisp, mul_smul_comm,
    finiteRankTrace_smul _ (finiteDimensional_range_mul_left P _ hP), mul_sub, mul_sub,
    finiteRankTrace_sub _ _ (finiteDimensional_range_sub _ _
      (finiteDimensional_range_mul_left P B hP) (finiteDimensional_range_mul_left P P hP))
      (finiteDimensional_range_mul_left P C hP),
    finiteRankTrace_sub _ _ (finiteDimensional_range_mul_left P B hP)
      (finiteDimensional_range_mul_left P P hP)]
  change 0 ≤ finiteRankTrace (P * P) at hPP
  calc 2 * ((t - 1)⁻¹ * (finiteRankTrace (P * B) - finiteRankTrace (P * P) -
          finiteRankTrace (P * C))) ≤ 2 * ((t - 1)⁻¹ * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
        (inv_nonneg.mpr (by linarith))) (by norm_num)
    _ = 2 / (t - 1) := by ring

end Vtlean.Finitary
