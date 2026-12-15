import Vtlean.Finitary.GeometricDisplacement

/-! # Finite orthonormal displacement tests for the actual geometric covariance

The limit may have infinite rank. The estimates below hold on every finite
orthonormal family and supply the Hilbert–Schmidt bounds needed for leakage.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

theorem geometricEnergyPartial_conjugation_displacement_properties
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    {t : ℝ} (ht : 1 ≤ t) (n : ℕ) (g : G) :
    let D := operatorConjugation (ρ g) (geometricEnergyPartial ρ S hS k t n) -
      geometricEnergyPartial ρ S hS k t n
    D.IsSymmetric ∧ FiniteDimensional ℝ (LinearMap.range D.toLinearMap) := by
  dsimp only
  have hf := geometricEnergyPartial_finiteDimensional_range ρ S hS k t n
  have hs := (geometricEnergyPartial_positive ρ S hS k ht n).isSymmetric
  exact ⟨(operatorConjugation_symmetric (ρ g) _ hs).sub hs,
    finiteDimensional_range_sub _ _ (operatorConjugation_finiteDimensional_range (ρ g) _ hf) hf⟩

omit [DiscreteMeasurableSpace G] in
/-- Operator-norm convergence of the finite geometric covariances. -/
theorem geometricEnergyPartial_tendsto (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {t : ℝ} (ht : 1 ≤ t) :
    Filter.Tendsto (geometricEnergyPartial ρ S hS k t) Filter.atTop
      (nhds (geometricWalkEnergy ρ S hS k t)) :=
  (geometricWalkEnergy_hasSum ρ S hS k ht).tendsto_sum_nat

/-- The dimension-free displacement estimate holds on every finite orthonormal test. -/
theorem geometricWalkEnergy_average_finiteTest_le {ι : Type*} [Fintype ι]
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 < t) (v : ι → E) (hv : Orthonormal ℝ v) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S, ∑ i,
      ‖(operatorConjugation (ρ s) (geometricWalkEnergy ρ S hS k t) -
        geometricWalkEnergy ρ S hS k t) (v i)‖ ^ 2 ≤ 2 / (t - 1) := by
  have hc : Continuous (fun A : E →L[ℝ] E =>
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, ∑ i, ‖(operatorConjugation (ρ s) A - A) (v i)‖ ^ 2) := by
    fun_prop
  apply le_of_tendsto (hc.continuousAt.tendsto.comp
    (geometricEnergyPartial_tendsto ρ S hS k ht.le))
  apply Filter.Eventually.of_forall
  intro n
  calc (S.card : ℝ)⁻¹ * ∑ s ∈ S, ∑ i,
        ‖(operatorConjugation (ρ s) (geometricEnergyPartial ρ S hS k t n) -
          geometricEnergyPartial ρ S hS k t n) (v i)‖ ^ 2
      ≤ (S.card : ℝ)⁻¹ * ∑ s ∈ S,
        finiteRankSquare (operatorConjugation (ρ s) (geometricEnergyPartial ρ S hS k t n) -
          geometricEnergyPartial ρ S hS k t n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro s _
        have h := geometricEnergyPartial_conjugation_displacement_properties ρ S hS k ht.le n s
        exact sum_norm_apply_sq_le_finiteRankSquare _ h.2 h.1 v hv
    _ ≤ 2 / (t - 1) := geometricEnergyPartial_hilbertSchmidt_invariance ρ S hS k henergy ht n

/-- A single generator is controlled on any finite orthonormal family. -/
theorem geometricWalkEnergy_generator_finiteTest_le {ι : Type*} [Fintype ι]
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 < t) {s : G} (hs : s ∈ S) (v : ι → E) (hv : Orthonormal ℝ v) :
    ∑ i, ‖(operatorConjugation (ρ s) (geometricWalkEnergy ρ S hS k t) -
      geometricWalkEnergy ρ S hS k t) (v i)‖ ^ 2 ≤ 2 * S.card / (t - 1) := by
  have h := mul_le_mul_of_nonneg_left
    (geometricWalkEnergy_average_finiteTest_le ρ S hS k henergy ht v hv)
    (Nat.cast_nonneg (α := ℝ) S.card)
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at h
  exact (Finset.single_le_sum (fun g _ => Finset.sum_nonneg (fun i _ => sq_nonneg _)) hs).trans
    (h.trans_eq (by ring))

/-- In manuscript time units the squared displacement is at most `4r/t`. -/
theorem geometricWalkEnergy_generator_finiteTest_le_four {ι : Type*} [Fintype ι]
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 2 ≤ t) {s : G} (hs : s ∈ S) (v : ι → E) (hv : Orthonormal ℝ v) :
    ∑ i, ‖(operatorConjugation (ρ s) (geometricWalkEnergy ρ S hS k t) -
      geometricWalkEnergy ρ S hS k t) (v i)‖ ^ 2 ≤ 4 * S.card / t := by
  apply (geometricWalkEnergy_generator_finiteTest_le ρ S hS k henergy
    (by linarith) hs v hv).trans
  apply (div_le_div_iff₀ (by linarith : 0 < t - 1) (by linarith : 0 < t)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) S.card]

/-- The same estimate controls the commutator on a finite orthonormal family,
which is the form used in the spectral-gap leakage argument. -/
theorem geometricWalkEnergy_commutator_finiteTest_le {ι : Type*} [Fintype ι]
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 2 ≤ t) {s : G} (hs : s ∈ S) (v : ι → E) (hv : Orthonormal ℝ v) :
    let A := geometricWalkEnergy ρ S hS k t
    let T := (ρ s).toContinuousLinearEquiv.toContinuousLinearMap
    ∑ i, ‖(T * A - A * T) (v i)‖ ^ 2 ≤ 4 * S.card / t := by
  classical
  have horth : Orthonormal ℝ (fun i => ρ s (v i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [(ρ s).inner_map_map]
    exact orthonormal_iff_ite.mp hv i j
  have h := geometricWalkEnergy_generator_finiteTest_le_four ρ S hS k henergy ht hs
    (fun i => ρ s (v i)) horth
  simpa [sub_apply, mul_apply_eq_comp] using h

/-- Each actual generator conjugation is small in operator norm as well. -/
theorem geometricWalkEnergy_conjugation_norm_sq_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 < t) {s : G} (hs : s ∈ S) :
    ‖operatorConjugation (ρ s) (geometricWalkEnergy ρ S hS k t) -
      geometricWalkEnergy ρ S hS k t‖ ^ 2 ≤ 2 * S.card / (t - 1) := by
  have hc : Continuous (fun A : E →L[ℝ] E => ‖operatorConjugation (ρ s) A - A‖ ^ 2) := by
    fun_prop
  apply le_of_tendsto (hc.continuousAt.tendsto.comp
    (geometricEnergyPartial_tendsto ρ S hS k ht.le))
  apply Filter.Eventually.of_forall
  intro n
  let D := fun g => operatorConjugation (ρ g) (geometricEnergyPartial ρ S hS k t n) -
    geometricEnergyPartial ρ S hS k t n
  have hp (g : G) := geometricEnergyPartial_conjugation_displacement_properties ρ S hS k ht.le n g
  have hn := norm_sq_le_finiteRankSquare (D s) (hp s).2 (hp s).1
  have hsum := Finset.single_le_sum
    (fun g _ => finiteRankSquare_nonneg (D g) (hp g).2 (hp g).1) hs
  have ha := mul_le_mul_of_nonneg_left
    (geometricEnergyPartial_hilbertSchmidt_invariance ρ S hS k henergy ht n)
    (Nat.cast_nonneg (α := ℝ) S.card)
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul] at ha
  exact (hn.trans hsum).trans (ha.trans_eq (by ring))

end Vtlean.Finitary
