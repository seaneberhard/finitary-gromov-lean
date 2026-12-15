import Vtlean.Finitary.RepresentationWalk
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite-rank energy and covariance operators for the product walk

These are actual bounded operators on a possibly infinite-dimensional real
Hilbert space. Their finite-dimensional ranges follow from finite walk support.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An operator-valued second moment, with no ambient dimension restriction. -/
noncomputable def pmfSecondMoment (p : PMF Ω) (f : Ω → E) : E →L[ℝ] E :=
  ∫ x, rankOne ℝ (f x) (f x) ∂p.toMeasure

theorem pmfSecondMoment_eq_sum (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    pmfSecondMoment p f = ∑ x ∈ hp.toFinset, (p x).toReal • rankOne ℝ (f x) (f x) := by
  exact PMF.integral_eq_sum_of_support_subset (by simp) _

/-- The operator quadratic form is precisely the scalar second moment. -/
theorem pmfSecondMoment_inner (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) (v : E) :
    ⟪pmfSecondMoment p f v, v⟫_ℝ = ∫ x, ⟪v, f x⟫_ℝ ^ 2 ∂p.toMeasure := by
  rw [pmfSecondMoment_eq_sum p hp, PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  simp [sum_apply, smul_apply, sum_inner, real_inner_smul_right, rankOne_apply,
    real_inner_comm, pow_two]

theorem pmfSecondMoment_positive (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    (pmfSecondMoment p f).IsPositive := by
  rw [pmfSecondMoment_eq_sum p hp]
  exact ContinuousLinearMap.isPositive_sum _ (fun x _ =>
    (isPositive_rankOne_self (f x)).smul_of_nonneg ENNReal.toReal_nonneg)

/-- A concrete finite spanning set for the range of the second-moment operator. -/
theorem pmfSecondMoment_range_le (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    LinearMap.range (pmfSecondMoment p f).toLinearMap ≤ Submodule.span ℝ (f '' p.support) := by
  rintro _ ⟨v, rfl⟩
  rw [ContinuousLinearMap.coe_coe, pmfSecondMoment_eq_sum p hp]
  simp only [sum_apply, smul_apply, rankOne_apply]
  apply Submodule.sum_mem
  intro x hx
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨x, hp.mem_toFinset.mp hx, rfl⟩

theorem pmfSecondMoment_finiteDimensional_range (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    FiniteDimensional ℝ (LinearMap.range (pmfSecondMoment p f).toLinearMap) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (f '' p.support)) :=
    Module.Finite.span_of_finite ℝ (hp.image f)
  exact Submodule.finiteDimensional_of_le (pmfSecondMoment_range_le p hp f)

omit [MeasurableSingletonClass Ω] [CompleteSpace E] in
/-- A dimension-free operator norm estimate from the second moment of vector norms. -/
theorem pmfSecondMoment_norm_le (p : PMF Ω) (f : Ω → E) :
    ‖pmfSecondMoment p f‖ ≤ ∫ x, ‖f x‖ ^ 2 ∂p.toMeasure := by
  calc ‖pmfSecondMoment p f‖ ≤ ∫ x, ‖rankOne ℝ (f x) (f x)‖ ∂p.toMeasure :=
      norm_integral_le_integral_norm _
    _ = _ := by simp [pow_two]

section Walk
variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The covariance of the centered evaluation vector after `n` steps. -/
noncomputable def walkCovariance (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) : E →L[ℝ] E :=
  pmfSecondMoment (generatorWalk S hS n 1) (centeredOrbit ρ S hS n k)

theorem walkCovariance_positive (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) : (walkCovariance ρ S hS n k).IsPositive :=
  pmfSecondMoment_positive _ (generatorWalk_support_finite S hS n 1) _

theorem walkCovariance_finiteDimensional_range (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) :
    FiniteDimensional ℝ (LinearMap.range (walkCovariance ρ S hS n k).toLinearMap) :=
  pmfSecondMoment_finiteDimensional_range _ (generatorWalk_support_finite S hS n 1) _

/-- Scalar evaluation commutes with the walk mean. -/
theorem generatorWalk_coefficient_mean (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k v : E) :
    ∫ g, ⟪v, ρ g k⟫_ℝ ∂(generatorWalk S hS n 1).toMeasure =
      ⟪v, (orbitAverage ρ S ^ n) k⟫_ℝ := by
  change ∫ g, (innerSL ℝ v) (ρ g k) ∂(generatorWalk S hS n 1).toMeasure = _
  rw [(innerSL ℝ v).integral_comp_comm
    (PMF.integrable_of_finite_support (generatorWalk_support_finite S hS n 1) _)]
  simp [generatorWalk_orbit_mean]

/-- Each covariance quadratic form is the variance of the actual coefficient
function along the product walk. -/
theorem walkCovariance_inner_variance (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k v : E) :
    ⟪walkCovariance ρ S hS n k v, v⟫_ℝ =
      ∫ g, (⟪v, ρ g k⟫_ℝ -
        ∫ x, ⟪v, ρ x k⟫_ℝ ∂(generatorWalk S hS n 1).toMeasure) ^ 2
        ∂(generatorWalk S hS n 1).toMeasure := by
  rw [walkCovariance, pmfSecondMoment_inner _ (generatorWalk_support_finite S hS n 1)]
  simp only [centeredOrbit_eq, inner_sub_right, generatorWalk_coefficient_mean]

/-- The energy operator at a group element, defined from the actual uniform step. -/
noncomputable def walkEnergyAt (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (x : G) : E →L[ℝ] E :=
  pmfSecondMoment (PMF.uniformOfFinset S hS) (fun s => ρ (x * s) k - ρ x k)

theorem walkEnergyAt_eq_sum (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (x : G) :
    walkEnergyAt ρ S hS k x = (S.card : ℝ)⁻¹ •
      ∑ s ∈ S, rankOne ℝ (ρ (x * s) k - ρ x k) (ρ (x * s) k - ρ x k) :=
  integral_uniform_generators S hS _

theorem walkEnergyAt_positive (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (x : G) : (walkEnergyAt ρ S hS k x).IsPositive :=
  pmfSecondMoment_positive _ (by simp) _

theorem walkEnergyAt_finiteDimensional_range (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (x : G) :
    FiniteDimensional ℝ (LinearMap.range (walkEnergyAt ρ S hS k x).toLinearMap) :=
  pmfSecondMoment_finiteDimensional_range _ (by simp) _

/-- The energy quadratic form agrees with the earlier coefficient-gradient expression. -/
theorem walkEnergyAt_inner (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k v : E) (x : G) :
    ⟪walkEnergyAt ρ S hS k x v, v⟫_ℝ = (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x) ^ 2 := by
  rw [walkEnergyAt, pmfSecondMoment_inner _ (by simp), integral_uniform_generators]
  simp [coefficientMap, inner_sub_right]

omit [CompleteSpace E] in
/-- Normalized seed energy bounds every translated energy operator by one. -/
theorem walkEnergyAt_norm_le_one (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) (x : G) :
    ‖walkEnergyAt ρ S hS k x‖ ≤ 1 := by
  have h := pmfSecondMoment_norm_le (PMF.uniformOfFinset S hS)
    (fun s => ρ (x * s) k - ρ x k)
  rw [integral_uniform_generators] at h
  have hnorm (s : G) : ‖ρ (x * s) k - ρ x k‖ = ‖ρ s k - k‖ := by
    rw [map_mul]
    change ‖ρ x (ρ s k) - ρ x k‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  simp only [hnorm, smul_eq_mul, henergy] at h
  exact h

end Walk
end Vtlean.Finitary
