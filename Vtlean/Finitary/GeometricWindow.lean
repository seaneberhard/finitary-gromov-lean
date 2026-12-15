import Vtlean.Finitary.CovarianceWindow

/-! # A selected covariance window with one actual spectral projection

The endpoint norm budget and an explicit time ladder select the window.
Dimension, retained energy, leakage, and the uniform terminal-covariance
estimate are proved for that same window. Gaussian packing is separate.
-/

namespace Vtlean.Finitary

open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [DiscreteMeasurableSpace G] in
/-- The initial inverse norm budget holds at every earlier real time. -/
theorem geometricWalkEnergy_lower_in_time_ladder (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {B t₀ t : ℝ}
    (hstart : B⁻¹ ≤ ‖geometricWalkEnergy ρ S hS k t₀‖) (ht : 1 ≤ t) (htt : t ≤ t₀) :
    B⁻¹ ≤ ‖geometricWalkEnergy ρ S hS k t‖ :=
  hstart.trans (geometricWalkEnergy_norm_antitone ρ S hS k ht htt)

/-- Select a window and its actual top space using only the endpoint norm
budget and the stated time bounds. No packing conclusion is assumed. -/
theorem exists_geometric_covariance_window
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    (time : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {B ε : ℝ} (hB : 0 < B)
    (htime : ∀ i ≤ n, 2 ≤ time i ∧ time i ≤ time 0)
    (hstart : B⁻¹ ≤ ‖geometricWalkEnergy ρ S hS k (time 0)‖)
    (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) :
    let K := B ^ (1 / (n : ℝ))
    let A := fun i => geometricWalkEnergy ρ S hS k (time i)
    ∃ i < n, B⁻¹ ≤ ‖A i‖ ∧ ‖A (i + 1)‖ ≤ K * ‖A i‖ ∧
      ∃ h ∈ Set.Icc (‖A i‖ / 2) (3 * ‖A i‖ / 4),
        (∀ μ ∈ spectrum ℝ (A i), ‖A i‖ ^ 2 / 64 ≤ |h - μ|) ∧
        ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
          U = compactHighSpace (A i) h ∧ A i * U.starProjection = U.starProjection * A i ∧
          (1 : ℕ) ≤ Module.finrank ℝ U ∧
          (Module.finrank ℝ U : ℝ) ≤ 2 / ‖A i‖ ∧
          (Module.finrank ℝ U : ℝ) ≤ 2 * B ∧
          projectionTrace U (A i) ≤ projectionTrace U (walkEnergyAt ρ S hS k 1) ∧
          (Module.finrank ℝ U : ℝ) * ‖A i‖ / 2 ≤ projectionTrace U (A i) ∧
          (∀ s ∈ S, ‖projectionLeakage U (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
            128 * Real.sqrt (S.card : ℝ) / (‖A i‖ ^ 2 * Real.sqrt (time i))) ∧
          (∀ m : ℕ, 2 ≤ m → time (i + 1) ≤ (m : ℝ) →
            ‖averagedWalkEnergy ρ S hS k m‖ ≤ 4 * K * ‖A i‖ ∧
            ‖walkCovariance ρ S hS m k‖ ≤ 8 * (m : ℝ) * K * ‖A i‖ + (m : ℝ) ^ 2 * ε) := by
  let K := B ^ (1 / (n : ℝ))
  let A := fun i => geometricWalkEnergy ρ S hS k (time i)
  have hK : 0 ≤ K := Real.rpow_nonneg hB.le _
  obtain ⟨i, hi, hwindow⟩ := geometricWalkEnergy_exists_window ρ S hS k henergy time hn hB
    hstart (by linarith [(htime n le_rfl).1])
  have hitime := htime i hi.le
  have hlo := geometricWalkEnergy_lower_in_time_ladder ρ S hS k hstart
    (by linarith [hitime.1]) hitime.2
  have hnorm : 0 < ‖A i‖ := geometricWalkEnergy_norm_pos ρ S hS k henergy
    (by linarith [hitime.1])
  obtain ⟨h, hh, hgap, U, hU, hUeq, hcomm, hdim, hbound, hret, hretlo, hleak⟩ :=
    geometricWalkEnergy_exists_top_space ρ S hS k henergy hitime.1
  have hdimB : (Module.finrank ℝ U : ℝ) ≤ 2 * B := by
    apply hbound.trans
    apply (div_le_iff₀ hnorm).mpr
    have h := mul_le_mul_of_nonneg_left hlo hB.le
    rw [mul_inv_cancel₀ hB.ne'] at h
    change 1 ≤ B * ‖A i‖ at h
    nlinarith
  refine ⟨i, hi, hlo, hwindow, h, hh, hgap, U, hU, hUeq, hcomm, hdim, hbound,
    hdimB, hret, hretlo, hleak, ?_⟩
  intro m hm hml
  have hlotime : 1 ≤ time (i + 1) := by linarith [(htime (i + 1) (by omega)).1]
  exact ⟨averagedWalkEnergy_norm_le_in_window ρ S hS k hlotime hwindow hm hml,
    walkCovariance_norm_le_in_window ρ S hS k hlotime hK hwindow hξ hm hml⟩

end Vtlean.Finitary
