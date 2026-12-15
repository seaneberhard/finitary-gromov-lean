import Vtlean.Finitary.WalkCovariance

/-!
# Conjugation averaging and the time-averaged energy operator

The operator `J_n` is defined from actual walk expectations and identified with
Cesàro averages of the conjugation averaging operator. The ambient Hilbert
space may be infinite-dimensional.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem conjugation_norm_le (U : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E) :
    ‖U.conjStarAlgEquiv A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro v
  simpa using A.le_opNorm (U.symm v)

/-- Conjugation by an orthogonal map is an isometry on bounded operators. -/
noncomputable def operatorConjugation (U : E ≃ₗᵢ[ℝ] E) :
    (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E) where
  toLinearEquiv := U.conjStarAlgEquiv.toAlgEquiv.toLinearEquiv
  norm_map' A := by
    apply le_antisymm (conjugation_norm_le U A)
    have h := conjugation_norm_le U.symm (U.conjStarAlgEquiv A)
    have he : U.symm.conjStarAlgEquiv (U.conjStarAlgEquiv A) = A := by ext v; simp
    rw [he] at h
    exact h

@[simp] theorem operatorConjugation_apply (U : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E) (v : E) :
    operatorConjugation U A v = U (A (U.symm v)) := rfl

/-- The actual conjugation representation, on the Banach space of bounded operators. -/
noncomputable def conjugationRepresentation (ρ : G →* E ≃ₗᵢ[ℝ] E) :
    G →* (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E) where
  toFun g := operatorConjugation (ρ g)
  map_one' := by
    ext A v
    change operatorConjugation (ρ 1) A v = A v
    rw [map_one]
    rfl
  map_mul' g h := by
    ext A v
    simp only [operatorConjugation_apply, map_mul]
    rfl

@[simp] theorem conjugationRepresentation_apply (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (g : G) (A : E →L[ℝ] E) :
    conjugationRepresentation ρ g A = operatorConjugation (ρ g) A := rfl

theorem operatorConjugation_rankOne (U : E ≃ₗᵢ[ℝ] E) (v : E) :
    operatorConjugation U (rankOne ℝ v v) = rankOne ℝ (U v) (U v) := by
  ext z
  simp [LinearIsometryEquiv.inner_map_eq_flip]

omit [CompleteSpace E] in
/-- Scalar multiples preserve finite-dimensional operator range, even at scalar zero. -/
theorem finiteDimensional_range_smul (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (c : ℝ) :
    FiniteDimensional ℝ (LinearMap.range (c • A).toLinearMap) := by
  exact Submodule.finiteDimensional_of_le (LinearMap.range_smul_le_range A.toLinearMap c)

omit [CompleteSpace E] in
/-- A finite sum of finite-rank operators has finite rank. -/
theorem finiteDimensional_range_sum {ι : Type*} (T : Finset ι) (A : ι → E →L[ℝ] E)
    (hA : ∀ i ∈ T, FiniteDimensional ℝ (LinearMap.range (A i).toLinearMap)) :
    FiniteDimensional ℝ (LinearMap.range (∑ i ∈ T, A i).toLinearMap) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change FiniteDimensional ℝ (LinearMap.range (0 : E →ₗ[ℝ] E))
      rw [LinearMap.range_zero]
      infer_instance
  | @insert i T hi ih =>
      rw [Finset.sum_insert hi]
      have : FiniteDimensional ℝ (LinearMap.range (A i).toLinearMap) := hA i (by simp)
      have : FiniteDimensional ℝ (LinearMap.range (∑ j ∈ T, A j).toLinearMap) :=
        ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      exact Submodule.finiteDimensional_of_le
        (LinearMap.range_add_le (A i).toLinearMap (∑ j ∈ T, A j).toLinearMap)

section FiniteIntegrals
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem pmfIntegral_positive (p : PMF Ω) (hp : p.support.Finite) (A : Ω → E →L[ℝ] E)
    (hA : ∀ x, (A x).IsPositive) : (∫ x, A x ∂p.toMeasure).IsPositive := by
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  exact ContinuousLinearMap.isPositive_sum _ (fun x _ => (hA x).smul_of_nonneg ENNReal.toReal_nonneg)

theorem pmfIntegral_finiteDimensional_range (p : PMF Ω) (hp : p.support.Finite)
    (A : Ω → E →L[ℝ] E)
    (hA : ∀ x, FiniteDimensional ℝ (LinearMap.range (A x).toLinearMap)) :
    FiniteDimensional ℝ (LinearMap.range (∫ x, A x ∂p.toMeasure).toLinearMap) := by
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  exact finiteDimensional_range_sum _ _ (fun x _ => finiteDimensional_range_smul _ (hA x) _)

theorem pmfIntegral_inner (p : PMF Ω) (hp : p.support.Finite) (A : Ω → E →L[ℝ] E) (v : E) :
    ⟪(∫ x, A x ∂p.toMeasure) v, v⟫_ℝ = ∫ x, ⟪A x v, v⟫_ℝ ∂p.toMeasure := by
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp),
    PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  simp [sum_apply, smul_apply, sum_inner, real_inner_smul_left]

end FiniteIntegrals

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Energy at `x` is the conjugate of the energy at the identity. -/
theorem walkEnergyAt_eq_conjugation (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (x : G) :
    walkEnergyAt ρ S hS k x =
      conjugationRepresentation ρ x (walkEnergyAt ρ S hS k 1) := by
  simp only [walkEnergyAt_eq_sum, one_mul, map_one,
    conjugationRepresentation_apply, map_smul, map_sum, operatorConjugation_rankOne]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have he : ρ (x * s) k - ρ x k = ρ x (ρ s k - k) := by rw [map_sub, map_mul]; rfl
  rw [he]
  rfl

/-- The Markov averaging operator on conjugates of bounded operators. -/
noncomputable def energyAveraging (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) :
    (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := orbitAverage (conjugationRepresentation ρ) S

/-- Expected energy at time `i` is the `i`-th conjugation-average iterate. -/
theorem expected_walkEnergyAt (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (i : ℕ) :
    ∫ g, walkEnergyAt ρ S hS k g ∂(generatorWalk S hS i 1).toMeasure =
      (energyAveraging ρ S ^ i) (walkEnergyAt ρ S hS k 1) := by
  have hfun : (fun g => walkEnergyAt ρ S hS k g) =
      (fun g => conjugationRepresentation ρ g (walkEnergyAt ρ S hS k 1)) :=
    funext (walkEnergyAt_eq_conjugation ρ S hS k)
  rw [hfun]
  simpa [energyAveraging] using generatorWalk_orbit_mean
    (conjugationRepresentation ρ) S hS i 1 (walkEnergyAt ρ S hS k 1)

/-- Time-averaged energy, defined by the actual walk. At time zero it is zero. -/
noncomputable def averagedWalkEnergy (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) : E →L[ℝ] E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
    ∫ g, walkEnergyAt ρ S hS k g ∂(generatorWalk S hS i 1).toMeasure

theorem averagedWalkEnergy_eq_iterates (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    averagedWalkEnergy ρ S hS k n = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      (energyAveraging ρ S ^ i) (walkEnergyAt ρ S hS k 1) := by
  simp [averagedWalkEnergy, expected_walkEnergyAt]

/-- The time-averaged energy is positive. -/
theorem averagedWalkEnergy_positive (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) : (averagedWalkEnergy ρ S hS k n).IsPositive := by
  apply ContinuousLinearMap.IsPositive.smul_of_nonneg _ (by positivity : 0 ≤ (n : ℝ)⁻¹)
  exact ContinuousLinearMap.isPositive_sum _ (fun i _ => pmfIntegral_positive _
    (generatorWalk_support_finite S hS i 1) _ (walkEnergyAt_positive ρ S hS k))

/-- Finite rank follows from actual finite walk supports, without restricting the ambient space. -/
theorem averagedWalkEnergy_finiteDimensional_range (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (averagedWalkEnergy ρ S hS k n).toLinearMap) := by
  apply finiteDimensional_range_smul
  apply finiteDimensional_range_sum
  intro i _
  exact pmfIntegral_finiteDimensional_range _ (generatorWalk_support_finite S hS i 1) _
    (walkEnergyAt_finiteDimensional_range ρ S hS k)

/-- Its quadratic form is exactly the average of expected coefficient energies. -/
theorem averagedWalkEnergy_inner (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k v : E) (n : ℕ) :
    ⟪averagedWalkEnergy ρ S hS k n v, v⟫_ℝ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      ∫ g, (S.card : ℝ)⁻¹ * ∑ s ∈ S,
        (coefficientMap ρ k v (g * s) - coefficientMap ρ k v g) ^ 2
        ∂(generatorWalk S hS i 1).toMeasure := by
  simp only [averagedWalkEnergy, smul_apply, sum_apply, real_inner_smul_left, sum_inner]
  congr 2
  funext i
  rw [pmfIntegral_inner _ (generatorWalk_support_finite S hS i 1)]
  simp only [walkEnergyAt_inner]

omit [CompleteSpace E] in
/-- Normalization gives a dimension-free operator norm bound for `J_n`. -/
theorem averagedWalkEnergy_norm_le_one (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) (n : ℕ) :
    ‖averagedWalkEnergy ρ S hS k n‖ ≤ 1 := by
  have hmean (i : ℕ) : ‖∫ g, walkEnergyAt ρ S hS k g ∂(generatorWalk S hS i 1).toMeasure‖ ≤ 1 := by
    apply (norm_integral_le_integral_norm _).trans
    have h := integral_mono
      (PMF.integrable_of_finite_support (generatorWalk_support_finite S hS i 1) _)
      (integrable_const (1 : ℝ)) (walkEnergyAt_norm_le_one ρ S hS k henergy)
    simpa using h
  by_cases hn : n = 0
  · simp [averagedWalkEnergy, hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [averagedWalkEnergy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n,
          ∫ g, walkEnergyAt ρ S hS k g ∂(generatorWalk S hS i 1).toMeasure‖
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hmean i)))
          (by positivity)
    _ = 1 := by simp [hn']

/-- The exact Cesàro telescoping identity used in covariance invariance. -/
theorem averagedWalkEnergy_displacement (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) :
    averagedWalkEnergy ρ S hS k n - energyAveraging ρ S (averagedWalkEnergy ρ S hS k n) =
      (n : ℝ)⁻¹ • (walkEnergyAt ρ S hS k 1 -
        (energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1)) := by
  let Φ := energyAveraging ρ S
  let A := walkEnergyAt ρ S hS k 1
  have ht : ∀ n : ℕ, (∑ i ∈ Finset.range n, (Φ ^ i) A) -
      Φ (∑ i ∈ Finset.range n, (Φ ^ i) A) = A - (Φ ^ n) A := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, map_add, pow_succ', mul_apply_eq_comp]
        rw [show (∑ i ∈ Finset.range n, (Φ ^ i) A) + (Φ ^ n) A -
            (Φ (∑ i ∈ Finset.range n, (Φ ^ i) A) + Φ ((Φ ^ n) A)) =
            ((∑ i ∈ Finset.range n, (Φ ^ i) A) - Φ (∑ i ∈ Finset.range n, (Φ ^ i) A)) +
              (Φ ^ n) A - Φ ((Φ ^ n) A) by abel, ih]
        abel
  rw [averagedWalkEnergy_eq_iterates, map_smul, ← smul_sub]
  exact congrArg ((n : ℝ)⁻¹ • ·) (ht n)

end Vtlean.Finitary
