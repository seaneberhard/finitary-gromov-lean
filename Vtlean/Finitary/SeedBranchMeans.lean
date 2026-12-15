import Vtlean.Finitary.FilteredEffectiveRank

/-! # Actual branch-mean budgets from normalized seed energy

A finite uniform average bounds every generator term. The existing filtered
seed mean-defect estimate is transported to the actual real branch means.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {α : Type*}

/-- A member of a finite uniform average is at most cardinality times its budget. -/
theorem finite_average_member_le (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
    (hf : ∀ s ∈ S, 0 ≤ f s) {e : ℝ}
    (hav : (S.card : ℝ)⁻¹ * ∑ s ∈ S, f s ≤ e) {s : α} (hs : s ∈ S) :
    f s ≤ (S.card : ℝ) * e := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have h := mul_le_mul_of_nonneg_left hav (Nat.cast_nonneg (α := ℝ) S.card)
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at h
  exact (Finset.single_le_sum hf hs).trans h

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem walkGenerator_displacement_sq_le_card
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {s : G} (hs : s ∈ S) : ‖ρ s k - k‖ ^ 2 ≤ (S.card : ℝ) := by
  simpa only [mul_one] using finite_average_member_le S hS
    (fun s => ‖ρ s k - k‖ ^ 2) (fun _ _ => sq_nonneg _) henergy.le hs

theorem walkBranchMean_defect_sq_le_card_mul
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E)
    {e : ℝ} (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤ e)
    {s : G} (hs : s ∈ S) :
    ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤ (S.card : ℝ) * e :=
  finite_average_member_le S hS _ (fun _ _ => sq_nonneg _) hdefect hs

/-- Normalized generator energy and the actual averaged defect bound the
actual branch mean directly, without any directional entropy hypothesis. -/
theorem walkBranchMean_sq_le_of_average_defect
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {e : ℝ} (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤ e)
    {s : G} (hs : s ∈ S) :
    ‖walkBranchMean ρ S n k s‖ ^ 2 ≤ 2 * (S.card : ℝ) * (1 + e) := by
  have ha := walkGenerator_displacement_sq_le_card ρ S hS k henergy hs
  have hd := walkBranchMean_defect_sq_le_card_mul ρ S hS n k hdefect hs
  have htri : ‖walkBranchMean ρ S n k s‖ ≤
      ‖ρ s k - k‖ + ‖ρ s k - k - walkBranchMean ρ S n k s‖ := by
    calc
      ‖walkBranchMean ρ S n k s‖ =
          ‖(ρ s k - k) - (ρ s k - k - walkBranchMean ρ S n k s)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖ρ s k - k‖ - ‖ρ s k - k - walkBranchMean ρ S n k s‖)]

theorem orthogonalWalkBranchMean_sq_le_of_average_defect
    (V : Submodule ℝ E) [CompleteSpace V] (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (n : ℕ) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {e : ℝ} (hdefect : (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ≤ e)
    {s : G} (hs : s ∈ S) :
    ‖V.orthogonalProjectionOnto (walkBranchMean ρ S n k s)‖ ^ 2 ≤
      2 * (S.card : ℝ) * (1 + e) :=
  (pow_le_pow_left₀ (norm_nonneg _) (V.norm_orthogonalProjectionOnto_apply_le _) 2).trans
    (walkBranchMean_sq_le_of_average_defect ρ S hS n k henergy hdefect hs)

section ComplexSeed

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
noncomputable local instance branchMeanSeedRealInner : InnerProductSpace ℝ F :=
  InnerProductSpace.rclikeToReal ℂ F

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The already proved filtered seed defect controls the actual real branch
means used by the covariance and Gaussian information infrastructure. -/
theorem filtered_walkBranchMean_defect_bound (ρ : G →* F ≃ₗᵢ[ℂ] F)
    (S : Finset G) (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    {ε : ℝ} (hε : 0 < ε) (x : F)
    (henergy : 2 * (⟪representationLaplacian ρ S (lowPassOp (representationLaplacian ρ S) ε x),
      lowPassOp (representationLaplacian ρ S) ε x⟫_ℂ).re = 1) (n : ℕ) :
    let k := lowPassOp (representationLaplacian ρ S) ε x
    (S.card : ℝ)⁻¹ * ∑ s ∈ S,
      ‖realRepresentation ρ s k - k - walkBranchMean (realRepresentation ρ) S n k s‖ ^ 2 ≤
        2 * (n : ℝ) ^ 2 * ε ^ 2 + ε := by
  have h := filtered_walkMeanDefectEnergy_le ρ S hS hsym hε x henergy n
  simpa only [walkMeanDefectEnergy, integral_uniform_generators, smul_eq_mul] using h


end ComplexSeed

end Vtlean.Finitary
