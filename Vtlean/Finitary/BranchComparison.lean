import Vtlean.Finitary.SharpKL
import Vtlean.Finitary.BranchCovariance

/-!
# The directional rank-one covariance comparison

Apply the sharp KL inequality to the actual first-step branch and unconditional
walk laws. A directional divergence at most `1/2` gives the manuscript's
rank-one comparison, without changing its constants.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {G E : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The unconditional centered coefficient has mean zero. -/
theorem centeredOrbit_coefficient_mean_zero (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k v : E) :
    (∫ g, ⟪v, centeredOrbit ρ S hS n k g⟫_ℝ ∂(generatorWalk S hS n 1).toMeasure) = 0 := by
  change (∫ g, (innerSL ℝ v) (centeredOrbit ρ S hS n k g)
    ∂(generatorWalk S hS n 1).toMeasure) = 0
  rw [(innerSL ℝ v).integral_comp_comm
    (PMF.integrable_of_finite_support (generatorWalk_support_finite S hS n 1) _),
    centeredOrbit_mean_zero, map_zero]

/-- The conditional centered coefficient has the proved branch mean. -/
theorem walkBranch_coefficient_mean (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k v : E) (s : G) :
    (∫ g, ⟪v, centeredOrbit ρ S hS (n + 1) k g⟫_ℝ
      ∂(generatorWalk S hS n s).toMeasure) = ⟪v, walkBranchMean ρ S n k s⟫_ℝ := by
  change (∫ g, (innerSL ℝ v) (centeredOrbit ρ S hS (n + 1) k g)
    ∂(generatorWalk S hS n s).toMeasure) = _
  rw [(innerSL ℝ v).integral_comp_comm
    (PMF.integrable_of_finite_support (generatorWalk_support_finite S hS n s) _),
    ← walkBranchMean_eq_integral ρ S hS n k s]
  rfl

/-- The manuscript's sharp KL estimate, with the actual covariance and branch mean. -/
theorem walkBranchMean_sharpKL (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k v : E) {s : G} (hs : s ∈ S) :
    ⟪v, walkBranchMean ρ S n k s⟫_ℝ ^ 2 ≤
      (2 / 3 : ℝ) * generatorDirectionalEntropy S hS (n + 1) s *
        (⟪operatorConjugation (ρ s) (walkCovariance ρ S hS n k) v, v⟫_ℝ +
          ⟪v, walkBranchMean ρ S n k s⟫_ℝ ^ 2) +
      (4 / 3 : ℝ) * generatorDirectionalEntropy S hS (n + 1) s *
        ⟪walkCovariance ρ S hS (n + 1) k v, v⟫_ℝ := by
  have h := sharpKL_integral_cauchySchwarz (generatorWalk S hS n s)
    (generatorWalk S hS (n + 1) 1) (generatorWalk_support_finite S hS (n + 1) 1)
    (generatorWalk_branch_support_subset S hS n hs) (fun g => ⟪v, centeredOrbit ρ S hS (n + 1) k g⟫_ℝ)
  rw [walkBranch_coefficient_mean, centeredOrbit_coefficient_mean_zero, sub_zero,
    walkBranch_coefficient_secondMoment,
    ← pmfSecondMoment_inner _ (generatorWalk_support_finite S hS (n + 1) 1)] at h
  simpa only [generatorDirectionalEntropy, Nat.add_sub_cancel, walkCovariance] using h

/-- Absorbing the squared branch mean preserves the exact coefficients `1` and `2`. -/
theorem walkBranchMean_rankOne_quadratic (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k v : E) {s : G} (hs : s ∈ S)
    (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    ⟪v, walkBranchMean ρ S n k s⟫_ℝ ^ 2 ≤
      generatorDirectionalEntropy S hS (n + 1) s *
        (⟪operatorConjugation (ρ s) (walkCovariance ρ S hS n k) v, v⟫_ℝ +
          2 * ⟪walkCovariance ρ S hS (n + 1) k v, v⟫_ℝ) := by
  have h := walkBranchMean_sharpKL ρ S hS n k v hs
  have hd := mul_le_mul_of_nonneg_right hD (sq_nonneg ⟪v, walkBranchMean ρ S n k s⟫_ℝ)
  nlinarith

/-- The actual conditional mean rank-one operator is dominated in positive-operator order. -/
theorem walkBranchMean_rankOne_comparison (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (n : ℕ) (k : E) {s : G} (hs : s ∈ S)
    (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    (generatorDirectionalEntropy S hS (n + 1) s •
        (operatorConjugation (ρ s) (walkCovariance ρ S hS n k) +
          (2 : ℝ) • walkCovariance ρ S hS (n + 1) k) -
      rankOne ℝ (walkBranchMean ρ S n k s) (walkBranchMean ρ S n k s)).IsPositive := by
  have hC : (operatorConjugation (ρ s) (walkCovariance ρ S hS n k)).IsPositive := by
    rw [← walkBranch_centered_covariance ρ S hS n k s]
    exact pmfSecondMoment_positive _ (generatorWalk_support_finite S hS n s) _
  have hpos := (hC.add ((walkCovariance_positive ρ S hS (n + 1) k).smul_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2))).smul_of_nonneg
        (generatorDirectionalEntropy_nonneg S hS (Nat.succ_pos n) hs)
  constructor
  · exact hpos.isSymmetric.sub (isPositive_rankOne_self (walkBranchMean ρ S n k s)).isSymmetric
  · intro v
    change 0 ≤ ⟪(generatorDirectionalEntropy S hS (n + 1) s •
        (operatorConjugation (ρ s) (walkCovariance ρ S hS n k) +
          (2 : ℝ) • walkCovariance ρ S hS (n + 1) k) -
      rankOne ℝ (walkBranchMean ρ S n k s) (walkBranchMean ρ S n k s)) v, v⟫_ℝ
    have h := walkBranchMean_rankOne_quadratic ρ S hS n k v hs hD
    simpa [sub_apply, smul_apply, add_apply, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, rankOne_apply, real_inner_comm, pow_two, mul_add, mul_assoc] using sub_nonneg.mpr h

variable [DecidableEq G]

/-- The directional smallness hypothesis follows from the actual entropy increment. -/
theorem walkBranchMean_rankOne_comparison_of_entropy (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) (k : E)
    (hsmall : (S.card : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ 1 / 2)
    {s : G} (hs : s ∈ S) :
    (generatorDirectionalEntropy S hS (n + 1) s •
        (operatorConjugation (ρ s) (walkCovariance ρ S hS n k) +
          (2 : ℝ) • walkCovariance ρ S hS (n + 1) k) -
      rankOne ℝ (walkBranchMean ρ S n k s) (walkBranchMean ρ S n k s)).IsPositive := by
  apply walkBranchMean_rankOne_comparison ρ S hS n k hs
  have h := generatorDirectionalEntropy_le_card_mul_increment S hS hsym h1 hgen (Nat.succ_pos n) hs
  exact h.trans (by simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hsmall)

end Vtlean.Finitary
