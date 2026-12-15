import Vtlean.Finitary.FiniteRankHilbertSchmidt

/-!
# Hilbert–Schmidt almost invariance of the averaged walk energy

The squared Hilbert–Schmidt displacement is expressed using `finiteRankSquare`.
The operators in the final estimate are symmetric and finite-rank, so the
finite-basis squared-norm theorem applies in the unrestricted Hilbert space.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pairing with the conjugation average is the average of the pairings. -/
theorem finiteRankTrace_mul_energyAveraging (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (A B : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) :
    finiteRankTrace (A * energyAveraging ρ S B) =
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, finiteRankTrace (A * operatorConjugation (ρ s) B) := by
  rw [energyAveraging, orbitAverage_apply, mul_smul_comm, Finset.mul_sum,
    finiteRankTrace_smul _ (finiteDimensional_range_sum _ _ (fun s _ =>
      finiteDimensional_range_mul_left A _ hA)),
    finiteRankTrace_sum _ _ (fun s _ => finiteDimensional_range_mul_left A _ hA)]
  rfl

/-- The exact quadratic displacement identity for averaging orthogonal conjugates. -/
theorem average_conjugation_square_eq (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S, finiteRankSquare (operatorConjugation (ρ s) A - A) =
      2 * finiteRankTrace (A * (A - energyAveraging ρ S A)) := by
  have hc (s : G) := operatorConjugation_finiteDimensional_range (ρ s) A hA
  have he (s : G) : finiteRankSquare (operatorConjugation (ρ s) A - A) =
      2 * finiteRankSquare A - 2 * finiteRankTrace (A * operatorConjugation (ρ s) A) := by
    rw [finiteRankSquare_sub _ _ (hc s) hA, finiteRankSquare_conjugation _ A hA,
      finiteRankTrace_mul_comm _ A (hc s) hA]
    ring
  rw [mul_sub, finiteRankTrace_sub _ _ (finiteDimensional_range_mul_left A A hA)
    (finiteDimensional_range_mul_left A _ hA), finiteRankTrace_mul_energyAveraging ρ S A A hA]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  dsimp [finiteRankSquare]
  field_simp

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Normalized energy gives a dimension-free squared Hilbert–Schmidt bound. -/
theorem averagedWalkEnergy_square_le_one (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) (n : ℕ) :
    finiteRankSquare (averagedWalkEnergy ρ S hS k n) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, averagedWalkEnergy, finiteRankSquare]
  have h := finiteRankSquare_le_trace_sq (averagedWalkEnergy ρ S hS k n)
    (averagedWalkEnergy_finiteDimensional_range ρ S hS k n)
    (averagedWalkEnergy_positive ρ S hS k n)
  rwa [averagedWalkEnergy_trace_one ρ S hS k henergy (Nat.pos_of_ne_zero hn), one_pow] at h

/-- Every displacement used in the invariance estimate is symmetric and finite-rank. -/
theorem averagedWalkEnergy_conjugation_displacement_properties (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ) (g : G) :
    let D := operatorConjugation (ρ g) (averagedWalkEnergy ρ S hS k n) -
      averagedWalkEnergy ρ S hS k n
    D.IsSymmetric ∧ FiniteDimensional ℝ (LinearMap.range D.toLinearMap) := by
  dsimp only
  have hf := averagedWalkEnergy_finiteDimensional_range ρ S hS k n
  have hs := (averagedWalkEnergy_positive ρ S hS k n).isSymmetric
  exact ⟨(operatorConjugation_symmetric (ρ g) _ hs).sub hs,
    finiteDimensional_range_sub _ _ (operatorConjugation_finiteDimensional_range (ρ g) _ hf) hf⟩

/-- In particular, the trace quadratic form of each displacement is nonnegative. -/
theorem averagedWalkEnergy_conjugation_square_nonneg (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ) (g : G) :
    0 ≤ finiteRankSquare (operatorConjugation (ρ g) (averagedWalkEnergy ρ S hS k n) -
      averagedWalkEnergy ρ S hS k n) := by
  have h := averagedWalkEnergy_conjugation_displacement_properties ρ S hS k n g
  exact finiteRankSquare_nonneg _ h.2 h.1

/-- The actual averaged walk energy is almost invariant in squared
Hilbert–Schmidt norm, with the manuscript's dimension-free constant `2/n`.
Time zero is included using Lean's `2/0 = 0` convention and `J_0 = 0`. -/
theorem averagedWalkEnergy_hilbertSchmidt_invariance (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1) (n : ℕ) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S,
        finiteRankSquare (operatorConjugation (ρ s) (averagedWalkEnergy ρ S hS k n) -
          averagedWalkEnergy ρ S hS k n) ≤ 2 / (n : ℝ) := by
  let J := averagedWalkEnergy ρ S hS k n
  let B := walkEnergyAt ρ S hS k 1
  let C := (energyAveraging ρ S ^ n) B
  have hJ : FiniteDimensional ℝ (LinearMap.range J.toLinearMap) :=
    averagedWalkEnergy_finiteDimensional_range ρ S hS k n
  have hB : FiniteDimensional ℝ (LinearMap.range B.toLinearMap) :=
    walkEnergyAt_finiteDimensional_range ρ S hS k 1
  have hC : FiniteDimensional ℝ (LinearMap.range C.toLinearMap) :=
    (congrArg (fun D : E →L[ℝ] E => FiniteDimensional ℝ (LinearMap.range D.toLinearMap))
      (expected_walkEnergyAt ρ S hS k n)).mp
        (pmfIntegral_finiteDimensional_range _ (generatorWalk_support_finite S hS n 1) _
          (walkEnergyAt_finiteDimensional_range ρ S hS k))
  have hpJ : J.IsPositive := averagedWalkEnergy_positive ρ S hS k n
  have hpB : B.IsPositive := walkEnergyAt_positive ρ S hS k 1
  have hpC : C.IsPositive := by
    dsimp [C, B]
    rw [← expected_walkEnergyAt]
    exact pmfIntegral_positive _ (generatorWalk_support_finite S hS n 1) _
      (walkEnergyAt_positive ρ S hS k)
  have hJB : finiteRankTrace (J * B) ≤ 1 := by
    have h := (finiteRankTrace_mul_bounds J B hJ hB hpJ hpB).2
    have ht : finiteRankTrace B = 1 := walkEnergyAt_trace_one ρ S hS k henergy 1
    rw [ht, mul_one] at h
    exact h.trans (averagedWalkEnergy_norm_le_one ρ S hS k henergy n)
  have hJC : 0 ≤ finiteRankTrace (J * C) :=
    (finiteRankTrace_mul_bounds J C hJ hC hpJ hpC).1
  rw [average_conjugation_square_eq ρ S hS _ hJ, averagedWalkEnergy_displacement]
  change 2 * finiteRankTrace (J * ((n : ℝ)⁻¹ • (B - C))) ≤ _
  rw [mul_smul_comm, mul_sub, finiteRankTrace_smul _
    (finiteDimensional_range_sub _ _ (finiteDimensional_range_mul_left J B hJ)
      (finiteDimensional_range_mul_left J C hJ)),
    finiteRankTrace_sub _ _ (finiteDimensional_range_mul_left J B hJ)
      (finiteDimensional_range_mul_left J C hJ)]
  calc 2 * ((n : ℝ)⁻¹ * (finiteRankTrace (J * B) - finiteRankTrace (J * C)))
      ≤ 2 * ((n : ℝ)⁻¹ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num)
    _ = 2 / (n : ℝ) := by ring

end Vtlean.Finitary
