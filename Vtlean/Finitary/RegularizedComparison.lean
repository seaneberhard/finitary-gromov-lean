import Vtlean.Finitary.BranchComparison
import Vtlean.Finitary.EnergyNorm
import Vtlean.Finitary.TerminalCovariance

/-!
# Regularized comparison of conditional mean rank-one operators

Monotonicity of the unnormalized energy sum and the terminal covariance bounds
turn the directional KL comparison into the manuscript's `6nD` bound.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quadratic form is bounded above by operator norm times squared vector norm. -/
theorem inner_apply_le_opNorm_sq (A : E →L[ℝ] E) (v : E) :
    ⟪A v, v⟫_ℝ ≤ ‖A‖ * ‖v‖ ^ 2 := by
  calc ⟪A v, v⟫_ℝ ≤ ‖A v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ (‖A‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg v)
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

variable [CompleteSpace E]

theorem operatorConjugation_inner (U : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E) (v : E) :
    ⟪operatorConjugation U A v, v⟫_ℝ = ⟪A (U.symm v), U.symm v⟫_ℝ :=
  U.inner_map_eq_flip _ _

theorem operatorConjugation_positive (U : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E)
    (hA : A.IsPositive) : (operatorConjugation U A).IsPositive := by
  constructor
  · exact operatorConjugation_symmetric U A hA.isSymmetric
  · intro v
    change 0 ≤ ⟪operatorConjugation U A v, v⟫_ℝ
    rw [operatorConjugation_inner]
    exact hA.inner_nonneg_left _

omit [CompleteSpace E] in
/-- Operator-norm displacement controls each quadratic form. -/
theorem inner_le_of_opNorm_sub_le (A B : E →L[ℝ] E) {δ : ℝ}
    (hδ : ‖A - B‖ ≤ δ) (v : E) :
    ⟪A v, v⟫_ℝ ≤ ⟪B v, v⟫_ℝ + δ * ‖v‖ ^ 2 := by
  have h := (inner_apply_le_opNorm_sq (A - B) v).trans
    (mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖v‖))
  simp only [sub_apply, inner_sub_left] at h
  linarith

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [CompleteSpace E] [DiscreteMeasurableSpace G] in
/-- The unnormalized averaged energy is its actual finite sum, also at time zero. -/
theorem scaled_averagedWalkEnergy_eq_sum (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ) :
    (n : ℝ) • averagedWalkEnergy ρ S hS k n =
      ∑ i ∈ Finset.range n,
        ∫ g, walkEnergyAt ρ S hS k g ∂(generatorWalk S hS i 1).toMeasure := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [averagedWalkEnergy, smul_smul, mul_inv_cancel₀ hn', one_smul]

omit [CompleteSpace E] [DiscreteMeasurableSpace G] in
/-- Consecutive unnormalized energies differ by a positive actual expected energy. -/
theorem scaled_averagedWalkEnergy_succ_sub (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) • averagedWalkEnergy ρ S hS k (n + 1) -
        (n : ℝ) • averagedWalkEnergy ρ S hS k n =
      ∫ g, walkEnergyAt ρ S hS k g ∂(generatorWalk S hS n 1).toMeasure := by
  rw [scaled_averagedWalkEnergy_eq_sum, scaled_averagedWalkEnergy_eq_sum, Finset.sum_range_succ]
  abel

theorem scaled_averagedWalkEnergy_succ_positive (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ) :
    (((n + 1 : ℕ) : ℝ) • averagedWalkEnergy ρ S hS k (n + 1) -
      (n : ℝ) • averagedWalkEnergy ρ S hS k n).IsPositive := by
  rw [scaled_averagedWalkEnergy_succ_sub]
  exact pmfIntegral_positive _ (generatorWalk_support_finite S hS n 1) _
    (walkEnergyAt_positive ρ S hS k)

theorem scaled_averagedWalkEnergy_succ_quadratic (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k v : E) (n : ℕ) :
    (n : ℝ) * ⟪averagedWalkEnergy ρ S hS k n v, v⟫_ℝ ≤
      ((n + 1 : ℕ) : ℝ) * ⟪averagedWalkEnergy ρ S hS k (n + 1) v, v⟫_ℝ := by
  have h := (scaled_averagedWalkEnergy_succ_positive ρ S hS k n).inner_nonneg_left v
  simpa only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left, sub_nonneg] using h

/-- The two covariance terms in the directional comparison satisfy the common
regularized energy bound, using actual generator displacement and seed error. -/
theorem walkBranch_covariance_sum_regularized (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k v : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) {s : G} (hs : s ∈ S) :
    ⟪operatorConjugation (ρ s) (walkCovariance ρ S hS n k) v, v⟫_ℝ +
      2 * ⟪walkCovariance ρ S hS (n + 1) k v, v⟫_ℝ ≤
        6 * ((n + 1 : ℕ) : ℝ) *
          (⟪averagedWalkEnergy ρ S hS k (n + 1) v, v⟫_ℝ +
            (Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε) * ‖v‖ ^ 2) := by
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  let N : ℝ := n + 1
  let δ := Real.sqrt (2 * S.card / N)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hnN : (n : ℝ) ≤ N := by dsimp [N]; linarith
  have hnorm := averagedWalkEnergy_conjugation_norm_le ρ S hS k henergy (n + 1) hs
  have hc := inner_le_of_opNorm_sub_le _ _ hnorm v
  have hc' : ⟪averagedWalkEnergy ρ S hS k (n + 1) ((ρ s).symm v), (ρ s).symm v⟫_ℝ ≤
      ⟪averagedWalkEnergy ρ S hS k (n + 1) v, v⟫_ℝ + δ * ‖v‖ ^ 2 := by
    simpa only [operatorConjugation_inner, Nat.cast_add, Nat.cast_one, N, δ] using hc
  have hmono := scaled_averagedWalkEnergy_succ_quadratic ρ S hS k ((ρ s).symm v) n
  have hpast := walkCovariance_terminal_seed_quadratic ρ S hS k ((ρ s).symm v) n hξ
  have hnow := walkCovariance_terminal_seed_quadratic ρ S hS k v (n + 1) hξ
  have hpast' : ⟪operatorConjugation (ρ s) (walkCovariance ρ S hS n k) v, v⟫_ℝ ≤
      2 * (n : ℝ) * ⟪averagedWalkEnergy ρ S hS k n ((ρ s).symm v), (ρ s).symm v⟫_ℝ +
        (n : ℝ) ^ 2 * ε * ‖v‖ ^ 2 := by
    simpa only [operatorConjugation_inner, LinearIsometryEquiv.norm_map] using hpast
  have hradius : (n : ℝ) ^ 2 * ε * ‖v‖ ^ 2 ≤ N ^ 2 * ε * ‖v‖ ^ 2 := by
    gcongr
  have htransport := mul_le_mul_of_nonneg_left hc' (show 0 ≤ 2 * N by positivity)
  have herror : 0 ≤ (4 * N * δ + 3 * N ^ 2 * ε) * ‖v‖ ^ 2 := by positivity
  simp only [Nat.cast_add, Nat.cast_one] at hmono hnow ⊢
  change _ ≤ 6 * N * (⟪averagedWalkEnergy ρ S hS k (n + 1) v, v⟫_ℝ + (δ + N * ε) * ‖v‖ ^ 2)
  nlinarith [hmono, hpast', hnow, hradius, htransport, herror]

/-- The regularized rank-one comparison in quadratic-form notation. -/
theorem walkBranchMean_regularized_quadratic (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k v : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) {s : G} (hs : s ∈ S)
    (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    ⟪v, walkBranchMean ρ S n k s⟫_ℝ ^ 2 ≤
      (6 * ((n + 1 : ℕ) : ℝ) * generatorDirectionalEntropy S hS (n + 1) s) *
        (⟪averagedWalkEnergy ρ S hS k (n + 1) v, v⟫_ℝ +
          (Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε) * ‖v‖ ^ 2) := by
  have h := walkBranchMean_rankOne_quadratic ρ S hS n k v hs hD
  have hb := mul_le_mul_of_nonneg_left
    (walkBranch_covariance_sum_regularized ρ S hS k v n henergy hξ hs)
    (generatorDirectionalEntropy_nonneg S hS (Nat.succ_pos n) hs)
  exact h.trans (hb.trans_eq (by ring))

/-- The actual conditional mean is bounded by `6(n+1)D` times the regularized energy. -/
theorem walkBranchMean_regularized_comparison (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) {s : G} (hs : s ∈ S)
    (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    ((6 * ((n + 1 : ℕ) : ℝ) * generatorDirectionalEntropy S hS (n + 1) s) •
        (averagedWalkEnergy ρ S hS k (n + 1) +
          (Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε) • (1 : E →L[ℝ] E)) -
      rankOne ℝ (walkBranchMean ρ S n k s) (walkBranchMean ρ S n k s)).IsPositive := by
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  have hpos := ((averagedWalkEnergy_positive ρ S hS k (n + 1)).add
    (ContinuousLinearMap.isPositive_one.smul_of_nonneg
      (show 0 ≤ Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε by positivity))).smul_of_nonneg
    (mul_nonneg (show 0 ≤ 6 * ((n + 1 : ℕ) : ℝ) by positivity) (generatorDirectionalEntropy_nonneg S hS (Nat.succ_pos n) hs))
  constructor
  · exact hpos.isSymmetric.sub (isPositive_rankOne_self (walkBranchMean ρ S n k s)).isSymmetric
  · intro v
    change 0 ≤ ⟪((6 * ((n + 1 : ℕ) : ℝ) * generatorDirectionalEntropy S hS (n + 1) s) •
        (averagedWalkEnergy ρ S hS k (n + 1) +
          (Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε) • (1 : E →L[ℝ] E)) -
      rankOne ℝ (walkBranchMean ρ S n k s) (walkBranchMean ρ S n k s)) v, v⟫_ℝ
    have h := walkBranchMean_regularized_quadratic ρ S hS k v n henergy hξ hs hD
    simpa [sub_apply, smul_apply, add_apply, inner_sub_left, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, rankOne_apply, real_inner_comm,
      real_inner_self_eq_norm_sq, pow_two, mul_add, mul_assoc] using sub_nonneg.mpr h

variable [DecidableEq G]

/-- The regularized operator comparison with directional smallness derived from entropy. -/
theorem walkBranchMean_regularized_of_entropy (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2)
    (hsmall : (S.card : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ 1 / 2)
    {s : G} (hs : s ∈ S) :
    ((6 * ((n + 1 : ℕ) : ℝ) * generatorDirectionalEntropy S hS (n + 1) s) •
        (averagedWalkEnergy ρ S hS k (n + 1) +
          (Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε) • (1 : E →L[ℝ] E)) -
      rankOne ℝ (walkBranchMean ρ S n k s) (walkBranchMean ρ S n k s)).IsPositive := by
  apply walkBranchMean_regularized_comparison ρ S hS k n henergy hξ hs
  have h := generatorDirectionalEntropy_le_card_mul_increment S hS hsym h1 hgen (Nat.succ_pos n) hs
  exact h.trans (by simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hsmall)

end Vtlean.Finitary
