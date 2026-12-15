import Vtlean.Finitary.CenteredEnergy

/-!
# The joint walk and accumulated centered innovations

A finite-support Markov law tracks the group position and the sum of transported
centered increments. Its group marginal is the actual generator product walk.
All moment identities are proved from this law and its uniform transitions.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

/-- The state records precisely the information needed for the innovation recursion. -/
structure InnovationState (G E : Type*) where
  position : G
  accumulated : E

/-- Discrete measurable structure is harmless for these finite-support state laws. -/
instance {G E : Type*} : MeasurableSpace (InnovationState G E) := ⊤
instance {G E : Type*} : DiscreteMeasurableSpace (InnovationState G E) := ⟨fun _ => trivial⟩

section FiniteMap
variable {α β F : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [MeasurableSpace β] [DiscreteMeasurableSpace β]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite-support change of variables, allowing different discrete source and target types. -/
theorem integral_map_finite_discrete (p : PMF α) (hp : p.support.Finite) (q : α → β) (f : β → F) :
    ∫ x, f x ∂(p.map q).toMeasure = ∫ x, f (q x) ∂p.toMeasure := by
  have hmap : (p.map q).support.Finite := by rw [PMF.support_map]; exact hp.image q
  have hf := (PMF.integrable_of_finite_support hmap f).aestronglyMeasurable
  rw [← PMF.toMeasure_map q p (Measurable.of_discrete)] at hf ⊢
  exact integral_map (Measurable.of_discrete.aemeasurable) hf

end FiniteMap

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

noncomputable def innovationStep (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (k : E)
    (z : InnovationState G E) (s : G) : InnovationState G E :=
  ⟨z.position * s, z.accumulated + ρ z.position (generatorInnovation ρ S k s)⟩

/-- The joint law of the product walk and its accumulated centered increments. -/
noncomputable def innovationWalk (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) : ℕ → PMF (InnovationState G E)
  | 0 => PMF.pure ⟨1, 0⟩
  | n + 1 => (innovationWalk ρ S hS k n).bind
      (fun z => (PMF.uniformOfFinset S hS).map (innovationStep ρ S k z))

theorem innovationWalk_support_finite (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) : (innovationWalk ρ S hS k n).support.Finite := by
  induction n with
  | zero => simp [innovationWalk]
  | succ n ih =>
      rw [innovationWalk, PMF.support_bind]
      apply Set.Finite.biUnion ih
      intro z _
      rw [PMF.support_map, PMF.support_uniformOfFinset]
      exact S.finite_toSet.image _

/-- The position marginal is the original product walk, not a replacement process. -/
theorem innovationWalk_position (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    (innovationWalk ρ S hS k n).map InnovationState.position = generatorWalk S hS n 1 := by
  induction n with
  | zero => simp [innovationWalk, generatorWalk, PMF.pure_map]
  | succ n ih =>
      rw [innovationWalk, generatorWalk, ← ih, PMF.bind_map, PMF.map_bind]
      congr 1
      funext z
      rw [PMF.map_comp]
      rfl

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Exact one-step tower identity on the joint law. -/
theorem innovationWalk_integral_succ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ)
    (f : InnovationState G E → F) :
    ∫ z, f z ∂(innovationWalk ρ S hS k (n + 1)).toMeasure =
      ∫ z, (∫ s, f (innovationStep ρ S k z s) ∂(PMF.uniformOfFinset S hS).toMeasure)
        ∂(innovationWalk ρ S hS k n).toMeasure := by
  rw [innovationWalk, PMF.integral_bind _ _ (innovationWalk_support_finite ρ S hS k n)
    (fun z => by rw [PMF.support_map, PMF.support_uniformOfFinset]; exact S.finite_toSet.image _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => integral_map_finite_discrete _ (by simp) _ f)

/-- Integrands depending only on position can be evaluated with the product-walk law. -/
theorem innovationWalk_position_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ) (f : G → F) :
    ∫ z, f z.position ∂(innovationWalk ρ S hS k n).toMeasure =
      ∫ g, f g ∂(generatorWalk S hS n 1).toMeasure := by
  rw [← innovationWalk_position ρ S hS k n,
    integral_map_finite_discrete _ (innovationWalk_support_finite ρ S hS k n)]

variable [CompleteSpace E]

/-- The accumulated innovation is centered at every time. -/
theorem innovationWalk_mean_zero (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    ∫ z, z.accumulated ∂(innovationWalk ρ S hS k n).toMeasure = 0 := by
  induction n with
  | zero => simp [innovationWalk, PMF.toMeasure_pure]
  | succ n ih =>
      rw [innovationWalk_integral_succ]
      have hstep (z : InnovationState G E) :
          (∫ s, (innovationStep ρ S k z s).accumulated ∂(PMF.uniformOfFinset S hS).toMeasure) =
          z.accumulated := by
        change (∫ s, z.accumulated + ρ z.position (generatorInnovation ρ S k s)
          ∂(PMF.uniformOfFinset S hS).toMeasure) = _
        rw [integral_add (integrable_const _) (PMF.integrable_of_finite_support (by simp) _),
          generatorInnovation_transported_mean_zero]
        simp
      simp_rw [hstep]
      exact ih

/-- Second moment of the accumulated innovation; the mean-zero theorem makes it its covariance. -/
noncomputable def innovationCovariance (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) : E →L[ℝ] E :=
  pmfSecondMoment (innovationWalk ρ S hS k n) InnovationState.accumulated

/-- The exact covariance increment is the expected conjugate of centered one-step energy. -/
theorem innovationCovariance_succ (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    innovationCovariance ρ S hS k (n + 1) = innovationCovariance ρ S hS k n +
      (energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1 -
        rankOne ℝ (orbitAverage ρ S k - k) (orbitAverage ρ S k - k)) := by
  rw [innovationCovariance, pmfSecondMoment, innovationWalk_integral_succ]
  have hstep (z : InnovationState G E) :
      (∫ s, rankOne ℝ (innovationStep ρ S k z s).accumulated
        (innovationStep ρ S k z s).accumulated ∂(PMF.uniformOfFinset S hS).toMeasure) =
      rankOne ℝ z.accumulated z.accumulated + conjugationRepresentation ρ z.position
        (walkEnergyAt ρ S hS k 1 -
          rankOne ℝ (orbitAverage ρ S k - k) (orbitAverage ρ S k - k)) :=
    generatorInnovation_transition_secondMoment ρ S hS k z.accumulated z.position
  simp_rw [hstep]
  rw [integral_add (PMF.integrable_of_finite_support (innovationWalk_support_finite ρ S hS k n) _)
    (PMF.integrable_of_finite_support (innovationWalk_support_finite ρ S hS k n) _)]
  rw [innovationWalk_position_integral ρ S hS k n (fun g => conjugationRepresentation ρ g
    (walkEnergyAt ρ S hS k 1 - rankOne ℝ (orbitAverage ρ S k - k) (orbitAverage ρ S k - k))),
    generatorWalk_orbit_mean]
  simp [energyAveraging, innovationCovariance, pmfSecondMoment]

/-- The full accumulated-innovation covariance formula, derived from the joint walk law. -/
theorem innovationCovariance_eq_sum (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    innovationCovariance ρ S hS k n = ∑ i ∈ Finset.range n,
      (energyAveraging ρ S ^ i) (walkEnergyAt ρ S hS k 1 -
        rankOne ℝ (orbitAverage ρ S k - k) (orbitAverage ρ S k - k)) := by
  induction n with
  | zero => simp [innovationCovariance, pmfSecondMoment, innovationWalk, PMF.toMeasure_pure]
  | succ n ih => rw [innovationCovariance_succ, Finset.sum_range_succ, ih]

/-- Conjugation-averaged rank-one energy is an actual positive second moment. -/
theorem energyAveraging_pow_rankOne (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (v : E) (n : ℕ) :
    (energyAveraging ρ S ^ n) (rankOne ℝ v v) =
      pmfSecondMoment (generatorWalk S hS n 1) (fun g => ρ g v) := by
  have hfun : (fun g => rankOne ℝ (ρ g v) (ρ g v)) =
      (fun g => conjugationRepresentation ρ g (rankOne ℝ v v)) :=
    funext (fun g => (operatorConjugation_rankOne (ρ g) v).symm)
  rw [pmfSecondMoment, hfun, generatorWalk_orbit_mean]
  simp [energyAveraging]

/-- Covariance plus the discarded drift energy equals the full accumulated energy. -/
theorem innovationCovariance_add_driftEnergy (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    innovationCovariance ρ S hS k n + ∑ i ∈ Finset.range n,
      pmfSecondMoment (generatorWalk S hS i 1) (fun g => ρ g (orbitAverage ρ S k - k)) =
        (n : ℝ) • averagedWalkEnergy ρ S hS k n := by
  rw [innovationCovariance_eq_sum, averagedWalkEnergy_eq_iterates]
  simp_rw [← energyAveraging_pow_rankOne ρ S hS, map_sub]
  rw [Finset.sum_sub_distrib, sub_add_cancel, smul_smul]
  by_cases hn : n = 0
  · simp [hn]
  · rw [mul_inv_cancel₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0), one_smul]

/-- The martingale covariance is bounded above by `n J_n` in positive-operator order. -/
theorem innovationCovariance_le_energy (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    ((n : ℝ) • averagedWalkEnergy ρ S hS k n - innovationCovariance ρ S hS k n).IsPositive := by
  rw [← innovationCovariance_add_driftEnergy, add_sub_cancel_left]
  exact ContinuousLinearMap.isPositive_sum _ (fun i _ => pmfSecondMoment_positive _
    (generatorWalk_support_finite S hS i 1) _)

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- The innovation covariance itself is positive and has finite-dimensional range. -/
theorem innovationCovariance_positive_finite (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    (innovationCovariance ρ S hS k n).IsPositive ∧
    FiniteDimensional ℝ (LinearMap.range (innovationCovariance ρ S hS k n).toLinearMap) :=
  ⟨pmfSecondMoment_positive _ (innovationWalk_support_finite ρ S hS k n) _,
    pmfSecondMoment_finiteDimensional_range _ (innovationWalk_support_finite ρ S hS k n) _⟩

/-- The drift sum is recovered from the state, so a third state coordinate is unnecessary. -/
noncomputable def innovationDrift (ρ : G →* E ≃ₗᵢ[ℝ] E) (k : E) (z : InnovationState G E) : E :=
  ρ z.position k - k - z.accumulated

omit [CompleteSpace E] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- Updating the state adds the transported one-step drift. -/
theorem innovationDrift_step (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (k : E) (z : InnovationState G E) (s : G) :
    innovationDrift ρ k (innovationStep ρ S k z s) =
      innovationDrift ρ k z + ρ z.position (orbitAverage ρ S k - k) := by
  simp only [innovationDrift, innovationStep, generatorInnovation, map_mul, map_sub]
  change ρ z.position (ρ s k) - k -
    (z.accumulated + (ρ z.position (ρ s k) - ρ z.position (orbitAverage ρ S k))) = _
  abel

omit [CompleteSpace E] [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- Every supported trajectory has drift norm at most `n ‖ξ‖`. -/
theorem innovationDrift_norm_le (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    ∀ z ∈ (innovationWalk ρ S hS k n).support,
      ‖innovationDrift ρ k z‖ ≤ (n : ℝ) * ‖orbitAverage ρ S k - k‖ := by
  induction n with
  | zero =>
      intro z hz
      have hz' : z = ⟨1, 0⟩ := by simpa [innovationWalk] using hz
      subst z
      simp [innovationDrift]
  | succ n ih =>
      intro z hz
      rw [innovationWalk, PMF.mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      rw [PMF.mem_support_map_iff] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      rw [innovationDrift_step]
      calc ‖innovationDrift ρ k w + ρ w.position (orbitAverage ρ S k - k)‖
          ≤ ‖innovationDrift ρ k w‖ + ‖ρ w.position (orbitAverage ρ S k - k)‖ := norm_add_le _ _
        _ ≤ (n : ℝ) * ‖orbitAverage ρ S k - k‖ + ‖orbitAverage ρ S k - k‖ := by
          rw [LinearIsometryEquiv.norm_map]
          exact add_le_add (ih w hw) le_rfl
        _ = ((n + 1 : ℕ) : ℝ) * ‖orbitAverage ρ S k - k‖ := by push_cast; ring

/-- The drift has the expected deterministic mean. -/
theorem innovationDrift_mean (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    ∫ z, innovationDrift ρ k z ∂(innovationWalk ρ S hS k n).toMeasure =
      (orbitAverage ρ S ^ n) k - k := by
  have hi (f : InnovationState G E → E) : Integrable f (innovationWalk ρ S hS k n).toMeasure :=
    PMF.integrable_of_finite_support (innovationWalk_support_finite ρ S hS k n) f
  simp only [innovationDrift]
  rw [integral_sub (hi _) (hi _), integral_sub (hi _) (hi _), innovationWalk_mean_zero,
    innovationWalk_position_integral ρ S hS k n (fun g => ρ g k), generatorWalk_orbit_mean]
  simp

/-- The centered orbit equals innovation plus centered drift on the same probability model. -/
theorem centeredOrbit_eq_innovation_add_drift (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (z : InnovationState G E) :
    centeredOrbit ρ S hS n k z.position = z.accumulated +
      (innovationDrift ρ k z - ∫ w, innovationDrift ρ k w ∂(innovationWalk ρ S hS k n).toMeasure) := by
  rw [centeredOrbit_eq, innovationDrift_mean]
  simp only [innovationDrift]
  abel

end Vtlean.Finitary
