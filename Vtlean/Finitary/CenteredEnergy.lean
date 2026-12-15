import Vtlean.Finitary.AveragedEnergy

/-!
# Centering finite operator-valued second moments

The one-step martingale innovation has energy `E - ξ ⊗ ξ*`. This identity
is derived from the actual uniform generator law, not assumed as an interface.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem integral_rankOne_left (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) (v : E) :
    ∫ x, rankOne ℝ (f x) v ∂p.toMeasure = rankOne ℝ (∫ x, f x ∂p.toMeasure) v := by
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp),
    PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  simp [map_sum, map_smul, sum_apply, smul_apply]

theorem integral_rankOne_right (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) (v : E) :
    ∫ x, rankOne ℝ v (f x) ∂p.toMeasure = rankOne ℝ v (∫ x, f x ∂p.toMeasure) := by
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp),
    PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  simp [map_sum, map_smul]

omit [CompleteSpace E] in
private theorem rankOne_sub_expand (v a : E) :
    rankOne ℝ (v - a) (v - a) = rankOne ℝ v v - rankOne ℝ v a -
      rankOne ℝ a v + rankOne ℝ a a := by
  ext z
  simp only [rankOne_apply, sub_apply, add_apply, inner_sub_left, smul_sub, sub_smul]
  abel

/-- Shifting the center changes a second moment by the two cross terms. -/
theorem pmfSecondMoment_sub (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) (a : E) :
    pmfSecondMoment p (fun x => f x - a) = pmfSecondMoment p f -
      rankOne ℝ (∫ x, f x ∂p.toMeasure) a - rankOne ℝ a (∫ x, f x ∂p.toMeasure) +
      rankOne ℝ a a := by
  have hi (F : Ω → E →L[ℝ] E) : Integrable F p.toMeasure :=
    PMF.integrable_of_finite_support hp F
  simp only [pmfSecondMoment, rankOne_sub_expand]
  rw [integral_add (hi _) (hi _),
    integral_sub (hi _) (hi _), integral_sub (hi _) (hi _),
    integral_rankOne_left p hp, integral_rankOne_right p hp]
  simp

/-- The exact operator variance identity for a finite-support PMF. -/
theorem pmfSecondMoment_centered (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    pmfSecondMoment p (fun x => f x - ∫ y, f y ∂p.toMeasure) =
      pmfSecondMoment p f - rankOne ℝ (∫ x, f x ∂p.toMeasure) (∫ x, f x ∂p.toMeasure) := by
  rw [pmfSecondMoment_sub p hp]
  abel

/-- Subtracting the mean rank-one term leaves a positive operator. -/
theorem pmfSecondMoment_sub_mean_positive (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    (pmfSecondMoment p f - rankOne ℝ (∫ x, f x ∂p.toMeasure) (∫ x, f x ∂p.toMeasure)).IsPositive := by
  rw [← pmfSecondMoment_centered p hp]
  exact pmfSecondMoment_positive p hp _

/-- Cross terms vanish when adding a deterministic vector to a centered increment. -/
theorem pmfSecondMoment_add_const_of_mean_zero (p : PMF Ω) (hp : p.support.Finite)
    (f : Ω → E) (hf : ∫ x, f x ∂p.toMeasure = 0) (a : E) :
    pmfSecondMoment p (fun x => f x + a) = pmfSecondMoment p f + rankOne ℝ a a := by
  have h := pmfSecondMoment_sub p hp f (-a)
  rw [hf] at h
  simpa using h

omit [MeasurableSingletonClass Ω] in
/-- Orthogonal transport of the vectors conjugates their second-moment operator. -/
theorem pmfSecondMoment_isometry (p : PMF Ω) (f : Ω → E) (U : E ≃ₗᵢ[ℝ] E) :
    pmfSecondMoment p (fun x => U (f x)) = operatorConjugation U (pmfSecondMoment p f) := by
  have hfun : (fun x => rankOne ℝ (U (f x)) (U (f x))) =
      (fun x => operatorConjugation U (rankOne ℝ (f x) (f x))) :=
    funext (fun x => (operatorConjugation_rankOne U (f x)).symm)
  simp only [pmfSecondMoment, hfun]
  exact (operatorConjugation U).toLinearIsometry.integral_comp_comm _

section Generators
variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The actual centered one-step increment. -/
noncomputable def generatorInnovation (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (k : E) (s : G) : E :=
  ρ s k - orbitAverage ρ S k

theorem generatorInnovation_mean_zero (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) :
    ∫ s, generatorInnovation ρ S k s ∂(PMF.uniformOfFinset S hS).toMeasure = 0 := by
  simp only [generatorInnovation]
  rw [integral_sub (PMF.integrable_of_finite_support (by simp) _) (integrable_const _),
    integral_uniform_generators]
  simp [orbitAverage_apply]

/-- The one-step covariance identity required for the martingale sum. -/
theorem generatorInnovation_secondMoment (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) :
    pmfSecondMoment (PMF.uniformOfFinset S hS) (generatorInnovation ρ S k) =
      walkEnergyAt ρ S hS k 1 -
        rankOne ℝ (orbitAverage ρ S k - k) (orbitAverage ρ S k - k) := by
  have hmean : (∫ s, (ρ s k - k) ∂(PMF.uniformOfFinset S hS).toMeasure) = orbitAverage ρ S k - k := by
    rw [integral_sub (PMF.integrable_of_finite_support (by simp) _) (integrable_const _),
      integral_uniform_generators]
    simp [orbitAverage_apply]
  have h := pmfSecondMoment_centered (PMF.uniformOfFinset S hS) (by simp) (fun s => ρ s k - k)
  rw [hmean] at h
  have he : walkEnergyAt ρ S hS k 1 =
      pmfSecondMoment (PMF.uniformOfFinset S hS) (fun s => ρ s k - k) := by
    simp [walkEnergyAt]
  rw [he]
  change pmfSecondMoment (PMF.uniformOfFinset S hS) (fun s => ρ s k - orbitAverage ρ S k) = _
  simpa only [sub_sub_sub_cancel_right] using h

/-- The centered one-step energy is positive, as needed before summing its translates. -/
theorem generatorInnovation_energy_positive (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) :
    (walkEnergyAt ρ S hS k 1 -
      rankOne ℝ (orbitAverage ρ S k - k) (orbitAverage ρ S k - k)).IsPositive := by
  rw [← generatorInnovation_secondMoment]
  exact pmfSecondMoment_positive _ (by simp) _

/-- At any current location, the transported innovation still has mean zero. -/
theorem generatorInnovation_transported_mean_zero (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (g : G) :
    ∫ s, ρ g (generatorInnovation ρ S k s) ∂(PMF.uniformOfFinset S hS).toMeasure = 0 := by
  calc (∫ s, ρ g (generatorInnovation ρ S k s) ∂(PMF.uniformOfFinset S hS).toMeasure)
      = ρ g (∫ s, generatorInnovation ρ S k s ∂(PMF.uniformOfFinset S hS).toMeasure) :=
        (ρ g).toLinearIsometry.integral_comp_comm _
    _ = 0 := by rw [generatorInnovation_mean_zero]; exact map_zero _

/-- Exact one-step second-moment update for the martingale innovation sum.
The location `g` and accumulated vector `m` are arbitrary current state values. -/
theorem generatorInnovation_transition_secondMoment (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k m : E) (g : G) :
    pmfSecondMoment (PMF.uniformOfFinset S hS) (fun s => m + ρ g (generatorInnovation ρ S k s)) =
      rankOne ℝ m m + conjugationRepresentation ρ g
        (walkEnergyAt ρ S hS k 1 -
          rankOne ℝ (orbitAverage ρ S k - k) (orbitAverage ρ S k - k)) := by
  have h := pmfSecondMoment_add_const_of_mean_zero (PMF.uniformOfFinset S hS) (by simp)
    (fun s => ρ g (generatorInnovation ρ S k s))
    (generatorInnovation_transported_mean_zero ρ S hS k g) m
  rw [pmfSecondMoment_isometry, generatorInnovation_secondMoment] at h
  simpa only [add_comm, conjugationRepresentation_apply] using h

end Generators
end Vtlean.Finitary
