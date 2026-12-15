import Vtlean.Finitary.InnovationWalk

/-!
# Terminal covariance from innovation and drift

The estimate is proved on the actual joint law, then transferred through its
verified position marginal to the original product-walk covariance.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A supported pointwise bound controls a finite-PMF expectation. -/
theorem integral_le_of_support_bound (p : PMF Ω) (hp : p.support.Finite) (f : Ω → ℝ)
    (c : ℝ) (hf : ∀ x ∈ p.support, f x ≤ c) : ∫ x, f x ∂p.toMeasure ≤ c := by
  have h : (∫ x, f x ∂p.toMeasure) ≤ (∫ _x : Ω, c ∂p.toMeasure) := by
    rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp),
      PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
    exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left
      (hf x (hp.mem_toFinset.mp hx)) ENNReal.toReal_nonneg)
  simpa using h

/-- Centering decreases each directional second moment. -/
theorem centered_inner_secondMoment_le (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) (v : E) :
    (∫ x, ⟪v, f x - ∫ y, f y ∂p.toMeasure⟫_ℝ ^ 2 ∂p.toMeasure) ≤
      ∫ x, ⟪v, f x⟫_ℝ ^ 2 ∂p.toMeasure := by
  rw [← pmfSecondMoment_inner p hp, pmfSecondMoment_centered p hp, sub_apply, inner_sub_left,
    pmfSecondMoment_inner p hp]
  exact sub_le_self _ ((isPositive_rankOne_self (∫ x, f x ∂p.toMeasure)).inner_nonneg_left v)

omit [CompleteSpace E] in
/-- The elementary squared triangle bound integrated in a fixed scalar direction. -/
theorem integral_inner_add_sq_le (p : PMF Ω) (hp : p.support.Finite) (f h : Ω → E) (v : E) :
    (∫ x, ⟪v, f x + h x⟫_ℝ ^ 2 ∂p.toMeasure) ≤
      2 * (∫ x, ⟪v, f x⟫_ℝ ^ 2 ∂p.toMeasure) + 2 * (∫ x, ⟪v, h x⟫_ℝ ^ 2 ∂p.toMeasure) := by
  have hi (q : Ω → ℝ) : Integrable q p.toMeasure := PMF.integrable_of_finite_support hp q
  calc (∫ x, ⟪v, f x + h x⟫_ℝ ^ 2 ∂p.toMeasure)
      ≤ ∫ x, 2 * ⟪v, f x⟫_ℝ ^ 2 + 2 * ⟪v, h x⟫_ℝ ^ 2 ∂p.toMeasure := by
        apply integral_mono (hi _) (hi _)
        intro x
        dsimp only
        rw [inner_add_right]
        nlinarith [sq_nonneg (⟪v, f x⟫_ℝ - ⟪v, h x⟫_ℝ)]
    _ = _ := by rw [integral_add (hi _) (hi _)]; simp [integral_const_mul]

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- The centered drift covariance is bounded by its pathwise norm estimate. -/
theorem innovationDrift_centered_secondMoment_le (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k v : E) (n : ℕ) :
    (∫ z, ⟪v, innovationDrift ρ k z -
        ∫ w, innovationDrift ρ k w ∂(innovationWalk ρ S hS k n).toMeasure⟫_ℝ ^ 2
      ∂(innovationWalk ρ S hS k n).toMeasure) ≤
        (n : ℝ) ^ 2 * ‖orbitAverage ρ S k - k‖ ^ 2 * ‖v‖ ^ 2 := by
  apply (centered_inner_secondMoment_le _ (innovationWalk_support_finite ρ S hS k n) _ v).trans
  apply integral_le_of_support_bound _ (innovationWalk_support_finite ρ S hS k n)
  intro z hz
  have h := (abs_real_inner_le_norm v (innovationDrift ρ k z)).trans
    (mul_le_mul_of_nonneg_left (innovationDrift_norm_le ρ S hS k n z hz) (norm_nonneg v))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sq_abs, mul_pow] using hsq.trans_eq (by ring)

/-- Terminal covariance in every direction, before substituting the seed Laplacian bound. -/
theorem walkCovariance_terminal_quadratic (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k v : E) (n : ℕ) :
    ⟪walkCovariance ρ S hS n k v, v⟫_ℝ ≤
      2 * (n : ℝ) * ⟪averagedWalkEnergy ρ S hS k n v, v⟫_ℝ +
        2 * (n : ℝ) ^ 2 * ‖orbitAverage ρ S k - k‖ ^ 2 * ‖v‖ ^ 2 := by
  have hcov : ⟪walkCovariance ρ S hS n k v, v⟫_ℝ =
      ∫ z, ⟪v, centeredOrbit ρ S hS n k z.position⟫_ℝ ^ 2
        ∂(innovationWalk ρ S hS k n).toMeasure := by
    rw [walkCovariance, pmfSecondMoment_inner _ (generatorWalk_support_finite S hS n 1),
      innovationWalk_position_integral ρ S hS k n (fun g => ⟪v, centeredOrbit ρ S hS n k g⟫_ℝ ^ 2)]
  rw [hcov]
  simp_rw [centeredOrbit_eq_innovation_add_drift ρ S hS k n]
  have hsum := integral_inner_add_sq_le (innovationWalk ρ S hS k n)
    (innovationWalk_support_finite ρ S hS k n) InnovationState.accumulated
    (fun z => innovationDrift ρ k z - ∫ w, innovationDrift ρ k w
      ∂(innovationWalk ρ S hS k n).toMeasure) v
  have hmart := (innovationCovariance_le_energy ρ S hS k n).inner_nonneg_left v
  change 0 ≤ ⟪((n : ℝ) • averagedWalkEnergy ρ S hS k n - innovationCovariance ρ S hS k n) v, v⟫_ℝ at hmart
  rw [sub_apply, inner_sub_left, smul_apply, real_inner_smul_left, innovationCovariance,
    pmfSecondMoment_inner _ (innovationWalk_support_finite ρ S hS k n)] at hmart
  have hdrift := innovationDrift_centered_secondMoment_le ρ S hS k v n
  nlinarith

/-- The terminal estimate with the normalized seed's Laplacian bound substituted. -/
theorem walkCovariance_terminal_seed_quadratic (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k v : E) (n : ℕ) {ε : ℝ}
    (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) :
    ⟪walkCovariance ρ S hS n k v, v⟫_ℝ ≤
      2 * (n : ℝ) * ⟪averagedWalkEnergy ρ S hS k n v, v⟫_ℝ +
        (n : ℝ) ^ 2 * ε * ‖v‖ ^ 2 := by
  have h := walkCovariance_terminal_quadratic ρ S hS k v n
  have he := mul_le_mul_of_nonneg_left hξ (show 0 ≤ 2 * (n : ℝ) ^ 2 * ‖v‖ ^ 2 by positivity)
  nlinarith

/-- The manuscript's terminal covariance bound in positive-operator order. -/
theorem walkCovariance_terminal_bound (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) {ε : ℝ}
    (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) :
    ((2 * (n : ℝ)) • averagedWalkEnergy ρ S hS k n + ((n : ℝ) ^ 2 * ε) •
      (1 : E →L[ℝ] E) - walkCovariance ρ S hS n k).IsPositive := by
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  have hpos := ((averagedWalkEnergy_positive ρ S hS k n).smul_of_nonneg
      (show 0 ≤ 2 * (n : ℝ) by positivity)).add
    (ContinuousLinearMap.isPositive_one.smul_of_nonneg (show 0 ≤ (n : ℝ) ^ 2 * ε by positivity))
  constructor
  · exact hpos.isSymmetric.sub (walkCovariance_positive ρ S hS n k).isSymmetric
  · intro v
    change 0 ≤ ⟪((2 * (n : ℝ)) • averagedWalkEnergy ρ S hS k n + ((n : ℝ) ^ 2 * ε) •
      (1 : E →L[ℝ] E) - walkCovariance ρ S hS n k) v, v⟫_ℝ
    simp only [sub_apply, add_apply, smul_apply, inner_sub_left, inner_add_left, real_inner_smul_left]
    change 0 ≤ 2 * (n : ℝ) * ⟪averagedWalkEnergy ρ S hS k n v, v⟫_ℝ +
      (n : ℝ) ^ 2 * ε * ⟪v, v⟫_ℝ - ⟪walkCovariance ρ S hS n k v, v⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    linarith [walkCovariance_terminal_seed_quadratic ρ S hS k v n hξ]

/-- Direct interface for the already proved normalized seed Laplacian estimate. -/
theorem walkCovariance_terminal_of_laplacian (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) {ε : ℝ}
    (hL : ‖seedLaplacian ρ S k‖ ^ 2 ≤ ε / 2) :
    ((2 * (n : ℝ)) • averagedWalkEnergy ρ S hS k n + ((n : ℝ) ^ 2 * ε) •
      (1 : E →L[ℝ] E) - walkCovariance ρ S hS n k).IsPositive := by
  apply walkCovariance_terminal_bound ρ S hS k n
  simpa only [orbitAverage_apply, seedLaplacian, norm_sub_rev] using hL

end Vtlean.Finitary
