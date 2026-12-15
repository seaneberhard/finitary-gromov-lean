import Vtlean.Finitary.AveragedEnergy
import Vtlean.Finitary.FiniteRankTrace
import Vtlean.Finitary.RegularizedComparison
import Vtlean.Finitary.GeometricAverage
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! # The actual geometrically averaged Cayley energy

This constructs the geometric covariance in the operator norm topology and
proves positivity, compactness, its resolvent identity, and monotonicity of its norm.
Trace-class convergence and trace identities are not asserted here.
-/

namespace Vtlean.Finitary

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Positivity is closed in the operator norm topology, also over real Hilbert space. -/
theorem isClosed_positiveOperators :
    IsClosed {A : E →L[ℝ] E | A.IsPositive} := by
  have heq : {A : E →L[ℝ] E | A.IsPositive} =
      (⋂ x : E, ⋂ y : E, {A : E →L[ℝ] E | ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ}) ∩
      (⋂ x : E, {A : E →L[ℝ] E | 0 ≤ ⟪A x, x⟫_ℝ}) := by
    ext A
    simp [ContinuousLinearMap.isPositive_iff, LinearMap.IsSymmetric]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
    (isClosed_iInter fun x => ?_)
  · exact isClosed_eq ((ContinuousLinearMap.apply ℝ E x).continuous.inner continuous_const)
      (continuous_const.inner (ContinuousLinearMap.apply ℝ E y).continuous)
  · exact isClosed_le continuous_const
      ((ContinuousLinearMap.apply ℝ E x).continuous.inner continuous_const)

omit [CompleteSpace E] in
theorem isPositive_of_hasSum {A : ℕ → E →L[ℝ] E} {B : E →L[ℝ] E}
    (hA : ∀ n, (A n).IsPositive) (hsum : HasSum A B) : B.IsPositive := by
  exact isClosed_positiveOperators.mem_of_tendsto hsum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun n => ContinuousLinearMap.isPositive_sum _ (fun i _ => hA i))

omit [CompleteSpace E] in
/-- A finite-rank continuous operator is compact by factoring through its range. -/
theorem isCompactOperator_of_finiteDimensional_range (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) : IsCompactOperator A := by
  let := hA
  exact (isCompactOperator_of_locallyCompactSpace_dom A.rangeRestrict).clm_comp A.range.subtypeL

theorem geometricTimeAverage_positive
    {Φ : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)} (hΦ : ‖Φ‖ ≤ 1)
    (hpos : ∀ A, A.IsPositive → (Φ A).IsPositive) {t : ℝ} (ht : 1 ≤ t)
    {A : E →L[ℝ] E} (hA : A.IsPositive) : (geometricTimeAverage Φ t A).IsPositive := by
  have hiter : ∀ n : ℕ, ((Φ ^ n) A).IsPositive := by
    intro n
    induction n with
    | zero => simpa using hA
    | succ n ih => simpa only [pow_succ', mul_apply_eq_comp] using hpos _ ih
  have hdiscount := (geometricTimeAverage_discount_bounds ht).1
  apply isPositive_of_hasSum (A := fun n : ℕ => (t⁻¹ * (1 - t⁻¹) ^ n) • (Φ ^ n) A)
    (fun n => (hiter n).smul_of_nonneg (by positivity))
  exact geometricTimeAverage_hasSum hΦ ht A

variable {G : Type*} [Group G]

/-- The concrete conjugation average is an operator-norm contraction. -/
theorem energyAveraging_norm_le_one (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) : ‖energyAveraging ρ S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  change ‖orbitAverage (conjugationRepresentation ρ) S A‖ ≤ _
  rw [orbitAverage_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ)⁻¹)]
  calc
    (S.card : ℝ)⁻¹ * ‖∑ s ∈ S, conjugationRepresentation ρ s A‖ ≤
        (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖A‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using norm_sum_le S (fun s => conjugationRepresentation ρ s A)
    _ = 1 * ‖A‖ := by simp [hc]

theorem energyAveraging_positive (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    {A : E →L[ℝ] E} (hA : A.IsPositive) : (energyAveraging ρ S A).IsPositive := by
  change (orbitAverage (conjugationRepresentation ρ) S A).IsPositive
  rw [orbitAverage_apply]
  exact (ContinuousLinearMap.isPositive_sum _
    (fun s _ => operatorConjugation_positive (ρ s) A hA)).smul_of_nonneg (by positivity)

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The manuscript's `A_t` for the actual representation and generator energy. -/
noncomputable def geometricWalkEnergy (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (t : ℝ) : E →L[ℝ] E :=
  geometricTimeAverage (energyAveraging ρ S) t (walkEnergyAt ρ S hS k 1)

omit [DiscreteMeasurableSpace G] in
theorem geometricWalkEnergy_hasSum (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) {t : ℝ} (ht : 1 ≤ t) :
    HasSum (fun n : ℕ => (t⁻¹ * (1 - t⁻¹) ^ n) •
      (energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1)) (geometricWalkEnergy ρ S hS k t) :=
  geometricTimeAverage_hasSum (energyAveraging_norm_le_one ρ S hS) ht _

theorem geometricWalkEnergy_positive (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) {t : ℝ} (ht : 1 ≤ t) :
    (geometricWalkEnergy ρ S hS k t).IsPositive :=
  geometricTimeAverage_positive (energyAveraging_norm_le_one ρ S hS)
    (fun _ hA => energyAveraging_positive ρ S hA) ht (walkEnergyAt_positive ρ S hS k 1)

/-- Compactness follows from the finite walk supports and operator-norm convergence. -/
theorem geometricWalkEnergy_compact (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) {t : ℝ} (ht : 1 ≤ t) :
    IsCompactOperator (geometricWalkEnergy ρ S hS k t) := by
  apply isCompactOperator_of_tendsto (geometricWalkEnergy_hasSum ρ S hS k ht).tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro n
  apply isCompactOperator_of_finiteDimensional_range
  apply finiteDimensional_range_sum
  intro i _
  apply finiteDimensional_range_smul
  rw [← expected_walkEnergyAt ρ S hS k i]
  exact pmfIntegral_finiteDimensional_range _ (generatorWalk_support_finite S hS i 1) _
    (walkEnergyAt_finiteDimensional_range ρ S hS k)

omit [DiscreteMeasurableSpace G] in
theorem geometricWalkEnergy_resolvent (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) {t : ℝ} (ht : 1 ≤ t) :
    walkEnergyAt ρ S hS k 1 = t • geometricWalkEnergy ρ S hS k t -
      (t - 1) • energyAveraging ρ S (geometricWalkEnergy ρ S hS k t) :=
  geometricTimeAverage_resolvent (energyAveraging_norm_le_one ρ S hS) ht _

omit [DiscreteMeasurableSpace G] in
theorem geometricWalkEnergy_norm_antitone (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    ‖geometricWalkEnergy ρ S hS k t‖ ≤ ‖geometricWalkEnergy ρ S hS k s‖ :=
  geometricTimeAverage_norm_antitone (energyAveraging_norm_le_one ρ S hS) hs hst _

theorem geometricWalkEnergy_norm_le_one (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 ≤ t) : ‖geometricWalkEnergy ρ S hS k t‖ ≤ 1 :=
  (geometricTimeAverage_norm_le (energyAveraging_norm_le_one ρ S hS) ht _).trans
    (walkEnergyAt_norm_le_one ρ S hS k henergy 1)

/-- Nonvanishing follows from the resolvent identity and the initial energy's
finite-rank trace, without assuming a trace for the geometric limit. -/
theorem geometricWalkEnergy_norm_pos (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 ≤ t) : 0 < ‖geometricWalkEnergy ρ S hS k t‖ := by
  apply norm_pos_iff.mpr
  intro hzero
  have hE := geometricWalkEnergy_resolvent ρ S hS k ht
  simp only [hzero, map_zero, smul_zero, sub_zero] at hE
  have htrace := walkEnergyAt_trace_one ρ S hS k henergy 1
  rw [hE] at htrace
  simp at htrace

end Vtlean.Finitary
