import Vtlean.Finitary.RegularizedComparison
import Vtlean.Finitary.SeedBranchMeans

/-! # A large energy-operator norm from the actual entropy increment

Only one large eigenvalue is needed. The branch comparison, covariance bounds
and normalized mean energy give the norm lower bound directly.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {G E : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Both adjacent covariance terms are bounded by the norm of the terminal
Cesàro energy. Conjugation preserves vector norms, so no almost-invariance
estimate or regularization shift is needed. -/
theorem walkBranch_covariance_sum_opNorm (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k v : E) (n : ℕ) {ε : ℝ}
    (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) (s : G) :
    ⟪operatorConjugation (ρ s) (walkCovariance ρ S hS n k) v, v⟫_ℝ +
      2 * ⟪walkCovariance ρ S hS (n + 1) k v, v⟫_ℝ ≤
      (6 * ((n + 1 : ℕ) : ℝ) * ‖averagedWalkEnergy ρ S hS k (n + 1)‖ +
        3 * ((n + 1 : ℕ) : ℝ) ^ 2 * ε) * ‖v‖ ^ 2 := by
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  have hpast := walkCovariance_terminal_seed_quadratic ρ S hS k ((ρ s).symm v) n hξ
  have hnow := walkCovariance_terminal_seed_quadratic ρ S hS k v (n + 1) hξ
  have hmono := scaled_averagedWalkEnergy_succ_quadratic ρ S hS k ((ρ s).symm v) n
  have hJpast := inner_apply_le_opNorm_sq (averagedWalkEnergy ρ S hS k (n + 1)) ((ρ s).symm v)
  have hJnow := inner_apply_le_opNorm_sq (averagedWalkEnergy ρ S hS k (n + 1)) v
  have hnorm := mul_le_mul_of_nonneg_left hJpast
    (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ))
  have hsq : (n : ℝ) ^ 2 * ε * ‖v‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * ε * ‖v‖ ^ 2 := by
    gcongr
    exact_mod_cast Nat.le_succ n
  rw [operatorConjugation_inner]
  simp only [LinearIsometryEquiv.norm_map] at hpast hJpast hnorm
  have hnowJ := mul_le_mul_of_nonneg_left hJnow
    (by positivity : 0 ≤ 2 * ((n + 1 : ℕ) : ℝ))
  nlinarith

/-- Test in the actual branch-mean direction and cancel its squared norm.
The zero branch mean is included. -/
theorem walkBranchMean_sq_le_entropy_opNorm (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ) {ε : ℝ}
    (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) {s : G} (hs : s ∈ S)
    (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    ‖walkBranchMean ρ S n k s‖ ^ 2 ≤ generatorDirectionalEntropy S hS (n + 1) s *
      (6 * ((n + 1 : ℕ) : ℝ) * ‖averagedWalkEnergy ρ S hS k (n + 1)‖ +
        3 * ((n + 1 : ℕ) : ℝ) ^ 2 * ε) := by
  let c := walkBranchMean ρ S n k s
  have hd := generatorDirectionalEntropy_nonneg S hS (Nat.succ_pos n) hs
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  have h := walkBranchMean_rankOne_quadratic ρ S hS n k c hs hD
  have hbound := mul_le_mul_of_nonneg_left
    (walkBranch_covariance_sum_opNorm ρ S hS k c n hξ s) hd
  have hcomp := h.trans hbound
  dsimp only [c] at hcomp
  simp only [real_inner_self_eq_norm_sq] at hcomp
  by_cases hz : c = 0
  · change ‖c‖ ^ 2 ≤ _
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · have hc : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    apply (mul_le_mul_iff_right₀ hc).mp
    convert hcomp using 1 <;> dsimp only [c] <;> ring

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] [CompleteSpace E] in
/-- Normalized generator energy transfers to average squared branch means via
the actual squared mean-defect budget. -/
theorem walkBranchMean_average_energy_lower (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {e : ℝ} (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤ e) :
    1 / 2 - e ≤ (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖walkBranchMean ρ S n k s‖ ^ 2 := by
  have hpoint (s : G) : ‖ρ s k - k‖ ^ 2 / 2 -
      ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤ ‖walkBranchMean ρ S n k s‖ ^ 2 := by
    have htri : ‖ρ s k - k‖ ≤ ‖walkBranchMean ρ S n k s‖ +
        ‖ρ s k - k - walkBranchMean ρ S n k s‖ := by
      calc ‖ρ s k - k‖ = ‖walkBranchMean ρ S n k s +
          (ρ s k - k - walkBranchMean ρ S n k s)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖walkBranchMean ρ S n k s‖ - ‖ρ s k - k - walkBranchMean ρ S n k s‖)]
  have hsum := Finset.sum_le_sum (s := S) (fun s _ => hpoint s)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
  have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) S.card))
  nlinarith

variable [DecidableEq G]

/-- The actual good entropy time forces a large Cesàro energy norm. The defect
and drift are explicit quantitative budgets, not substitute norm assumptions. -/
theorem averagedWalkEnergy_norm_ge_of_entropy_defect (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε θ : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) (hθ : 1 ≤ θ)
    (hgood : ((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ θ)
    (hsmall : (S.card : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ 1 / 2)
    (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤ 1 / 8)
    (hdrift : θ * ((n + 1 : ℕ) : ℝ) * ε ≤ 1 / 64) :
    1 / (64 * θ) ≤ ‖averagedWalkEnergy ρ S hS k (n + 1)‖ := by
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  have hmean := walkBranchMean_average_energy_lower ρ S k n henergy hdefect
  have hD (s : G) (hs : s ∈ S) : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2 :=
    (generatorDirectionalEntropy_le_card_mul_increment S hS hsym h1 hgen
      (Nat.succ_pos n) hs).trans (by simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hsmall)
  have hsum := Finset.sum_le_sum (s := S) (fun s hs =>
    walkBranchMean_sq_le_entropy_opNorm ρ S hS k n hξ hs (hD s hs))
  have hav := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) S.card))
  have hsumD : (S.card : ℝ)⁻¹ * ∑ s ∈ S, generatorDirectionalEntropy S hS (n + 1) s =
      generatorEntropy S hS (n + 1) - generatorEntropy S hS n := by
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
      generatorDirectionalEntropy_average S hS hsym h1 hgen (Nat.succ_pos n)
  rw [← Finset.sum_mul] at hav
  rw [← mul_assoc, hsumD] at hav
  have hmul := mul_le_mul_of_nonneg_right hgood
    (by positivity : 0 ≤ 6 * ‖averagedWalkEnergy ρ S hS k (n + 1)‖ +
      3 * ((n + 1 : ℕ) : ℝ) * ε)
  apply (div_le_iff₀ (by positivity : 0 < 64 * θ)).mpr
  nlinarith

end Vtlean.Finitary
