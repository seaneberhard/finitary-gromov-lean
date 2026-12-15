import Vtlean.Finitary.EnergyInvariance

/-!
# Operator-norm control of the averaged energy displacement

The Hilbert–Schmidt estimate yields a bound for each generator. The comparison
with operator norm is proved on the finite range, without assuming the ambient
Hilbert space finite-dimensional.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parseval on the range and symmetry bound every image by the trace quadratic form. -/
theorem norm_apply_sq_le_finiteRankSquare (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (hs : A.IsSymmetric) (x : E) :
    ‖A x‖ ^ 2 ≤ finiteRankSquare A * ‖x‖ ^ 2 := by
  let W := LinearMap.range A.toLinearMap
  let b := stdOrthonormalBasis ℝ W
  have he : ‖A x‖ ^ 2 = ∑ j, ⟪A (b j), x⟫_ℝ ^ 2 := by
    calc ‖A x‖ ^ 2 = ∑ j, ⟪(b j : E), A x⟫_ℝ ^ 2 :=
        (b.sum_sq_inner_right (⟨A x, x, rfl⟩ : W)).symm
      _ = ∑ j, ⟪A (b j), x⟫_ℝ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (fun t : ℝ => t ^ 2) (hs (b j) x).symm
  rw [he, finiteRankSquare_eq_sum_norm_sq A hs W le_rfl b, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  simpa only [← pow_two, real_inner_self_eq_norm_sq] using
    real_inner_mul_inner_self_le (A (b j)) x

/-- The operator norm is at most the finite-rank Hilbert–Schmidt norm. -/
theorem norm_sq_le_finiteRankSquare (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (hs : A.IsSymmetric) :
    ‖A‖ ^ 2 ≤ finiteRankSquare A := by
  have ht := finiteRankSquare_nonneg A hA hs
  have hn : ‖A‖ ≤ Real.sqrt (finiteRankSquare A) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt ht]
    exact norm_apply_sq_le_finiteRankSquare A hA hs x
  calc ‖A‖ ^ 2 ≤ Real.sqrt (finiteRankSquare A) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = finiteRankSquare A := Real.sq_sqrt ht

variable {G : Type*} [Group G] [CompleteSpace E]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Every generator displacement obeys the squared operator-norm bound `2|S|/n`. -/
theorem averagedWalkEnergy_conjugation_norm_sq_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    (n : ℕ) {s : G} (hs : s ∈ S) :
    ‖operatorConjugation (ρ s) (averagedWalkEnergy ρ S hS k n) -
      averagedWalkEnergy ρ S hS k n‖ ^ 2 ≤ 2 * S.card / (n : ℝ) := by
  let D := fun g => operatorConjugation (ρ g) (averagedWalkEnergy ρ S hS k n) -
    averagedWalkEnergy ρ S hS k n
  have hp := averagedWalkEnergy_conjugation_displacement_properties ρ S hS k n s
  have hnorm : ‖D s‖ ^ 2 ≤ finiteRankSquare (D s) := norm_sq_le_finiteRankSquare _ hp.2 hp.1
  have hsingle : finiteRankSquare (D s) ≤ ∑ g ∈ S, finiteRankSquare (D g) :=
    Finset.single_le_sum (fun g _ => averagedWalkEnergy_conjugation_square_nonneg ρ S hS k n g) hs
  have havg := averagedWalkEnergy_hilbertSchmidt_invariance ρ S hS k henergy n
  have hsum := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg (α := ℝ) S.card)
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at hsum
  exact (hnorm.trans hsingle).trans (hsum.trans_eq (by ring))

/-- The square-root bound supplies the regularization error uniformly in generators. -/
theorem averagedWalkEnergy_conjugation_norm_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    (n : ℕ) {s : G} (hs : s ∈ S) :
    ‖operatorConjugation (ρ s) (averagedWalkEnergy ρ S hS k n) -
      averagedWalkEnergy ρ S hS k n‖ ≤ Real.sqrt (2 * S.card / (n : ℝ)) := by
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  exact averagedWalkEnergy_conjugation_norm_sq_le ρ S hS k henergy n hs

end Vtlean.Finitary
