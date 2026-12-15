import Vtlean.Finitary.TerminalCovariance
import Vtlean.Finitary.FiniteRankHilbertSchmidt

/-! # Actual Hilbert norm moments of the centered walk

The already constructed joint innovation law supplies the full norm moment
without imposing finite dimension on the ambient representation space.
-/

namespace Vtlean.Finitary

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Centering decreases the full squared Hilbert norm moment. -/
theorem finitePMF_centered_norm_secondMoment_le
    (p : PMF α) (hp : p.support.Finite) (f : α → E) :
    (∫ x, ‖f x - ∫ y, f y ∂p.toMeasure‖ ^ 2 ∂p.toMeasure) ≤
      ∫ x, ‖f x‖ ^ 2 ∂p.toMeasure := by
  rw [← finiteRankTrace_secondMoment p hp, pmfSecondMoment_centered p hp,
    finiteRankTrace_sub _ _ (pmfSecondMoment_finiteDimensional_range p hp f)
      (rankOne_finiteDimensional_range _ _), finiteRankTrace_secondMoment p hp,
    finiteRankTrace_rankOne, real_inner_self_eq_norm_sq]
  exact sub_le_self _ (sq_nonneg _)

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
/-- Squared triangle inequality integrated under the actual finite PMF. -/
theorem finitePMF_norm_add_sq_le (p : PMF α) (hp : p.support.Finite) (f h : α → E) :
    (∫ x, ‖f x + h x‖ ^ 2 ∂p.toMeasure) ≤
      2 * (∫ x, ‖f x‖ ^ 2 ∂p.toMeasure) + 2 * (∫ x, ‖h x‖ ^ 2 ∂p.toMeasure) := by
  have hi (q : α → ℝ) : Integrable q p.toMeasure := PMF.integrable_of_finite_support hp q
  calc
    (∫ x, ‖f x + h x‖ ^ 2 ∂p.toMeasure) ≤
        ∫ x, 2 * ‖f x‖ ^ 2 + 2 * ‖h x‖ ^ 2 ∂p.toMeasure := by
      apply integral_mono (hi _) (hi _)
      intro x
      have ht := norm_add_le (f x) (h x)
      have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
      nlinarith [sq_nonneg (‖f x‖ - ‖h x‖)]
    _ = _ := by rw [integral_add (hi _) (hi _)]; simp only [integral_const_mul]

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The mean square norm of the actual accumulated martingale innovation is
at most elapsed time, by the checked covariance order and trace-one energy. -/
theorem innovationWalk_norm_secondMoment_le
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) (n : ℕ) :
    (∫ z, ‖z.accumulated‖ ^ 2 ∂(innovationWalk ρ S hS k n).toMeasure) ≤ (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [innovationWalk, PMF.toMeasure_pure]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hJ := averagedWalkEnergy_finiteDimensional_range ρ S hS k n
  have hC := (innovationCovariance_positive_finite ρ S hS k n).2
  have h := finiteRankTrace_nonneg _
    (finiteDimensional_range_sub _ _ (finiteDimensional_range_smul _ hJ _) hC)
    (innovationCovariance_le_energy ρ S hS k n)
  rw [finiteRankTrace_sub _ _ (finiteDimensional_range_smul _ hJ _) hC,
    finiteRankTrace_smul _ hJ, averagedWalkEnergy_trace_one ρ S hS k henergy hnpos,
    mul_one, innovationCovariance, finiteRankTrace_secondMoment _
      (innovationWalk_support_finite ρ S hS k n)] at h
  linarith

/-- The centered representation walk has the genuine norm-moment budget
`2n + 2n² ‖ξ‖²`, independent of ambient dimension. -/
theorem walkCenteredOrbit_norm_secondMoment_le
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) (n : ℕ) :
    (∫ g, ‖centeredOrbit ρ S hS n k g‖ ^ 2 ∂(generatorWalk S hS n 1).toMeasure) ≤
      2 * (n : ℝ) + 2 * (n : ℝ) ^ 2 * ‖orbitAverage ρ S k - k‖ ^ 2 := by
  let p := innovationWalk ρ S hS k n
  have hp := innovationWalk_support_finite ρ S hS k n
  have hmart := innovationWalk_norm_secondMoment_le ρ S hS k henergy n
  have hdrift : (∫ z, ‖innovationDrift ρ k z - ∫ w, innovationDrift ρ k w ∂p.toMeasure‖ ^ 2
      ∂p.toMeasure) ≤ (n : ℝ) ^ 2 * ‖orbitAverage ρ S k - k‖ ^ 2 := by
    apply (finitePMF_centered_norm_secondMoment_le p hp (innovationDrift ρ k)).trans
    apply integral_le_of_support_bound p hp
    intro z hz
    have h := pow_le_pow_left₀ (norm_nonneg _) (innovationDrift_norm_le ρ S hS k n z hz) 2
    simpa only [mul_pow] using h
  rw [← innovationWalk_position_integral ρ S hS k n
    (fun g => ‖centeredOrbit ρ S hS n k g‖ ^ 2)]
  simp_rw [centeredOrbit_eq_innovation_add_drift]
  have h := finitePMF_norm_add_sq_le p hp InnovationState.accumulated
    (fun z => innovationDrift ρ k z - ∫ w, innovationDrift ρ k w ∂p.toMeasure)
  exact h.trans (by dsimp only [p] at hdrift ⊢; linarith)

/-- The manuscript drift smallness condition gives a concrete linear moment
ceiling `3n`; no replacement moment assumption is used. -/
theorem walkCenteredOrbit_norm_secondMoment_le_three_mul
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) (n : ℕ)
    (hdrift : (n : ℝ) * ‖orbitAverage ρ S k - k‖ ^ 2 ≤ 1 / 2) :
    (∫ g, ‖centeredOrbit ρ S hS n k g‖ ^ 2 ∂(generatorWalk S hS n 1).toMeasure) ≤
      3 * (n : ℝ) := by
  have h := walkCenteredOrbit_norm_secondMoment_le ρ S hS k henergy n
  have hd := mul_le_mul_of_nonneg_left hdrift (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

end Vtlean.Finitary
