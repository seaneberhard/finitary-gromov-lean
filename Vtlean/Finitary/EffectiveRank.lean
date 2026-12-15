import Vtlean.Finitary.ResolventTrace

/-!
# Effective rank from the actual directional entropy and mean defect

The regularization is chosen explicitly from the displacement bound, seed error,
and actual squared mean defect. The trace bound is proved for this choice.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {G E : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Mean-defect energy at terminal time `n+1`, with `n` remaining branch steps. -/
noncomputable def walkMeanDefectEnergy (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) : ℝ :=
  ∫ s, ‖ρ s k - k - walkBranchMean ρ S n k s‖ ^ 2 ∂(PMF.uniformOfFinset S hS).toMeasure

omit [DiscreteMeasurableSpace G] [CompleteSpace E] in
theorem walkMeanDefectEnergy_nonneg (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) : 0 ≤ walkMeanDefectEnergy ρ S hS k n :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- The actual regularization shift, including the actual mean-defect energy. -/
noncomputable def effectiveRankShift (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε +
    walkMeanDefectEnergy ρ S hS k n

omit [DiscreteMeasurableSpace G] [CompleteSpace E] in
theorem effectiveRankShift_pos (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < effectiveRankShift ρ S hS k n ε := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hd : 0 < Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) := by positivity
  have he := walkMeanDefectEnergy_nonneg ρ S hS k n
  dsimp [effectiveRankShift]
  positivity

omit [DiscreteMeasurableSpace G] [CompleteSpace E] in
theorem effectiveRankShift_ge_base (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) (ε : ℝ) :
    Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε ≤
      effectiveRankShift ρ S hS k n ε := by
  have h := walkMeanDefectEnergy_nonneg ρ S hS k n
  dsimp [effectiveRankShift]
  linarith

omit [DiscreteMeasurableSpace G] [CompleteSpace E] in
theorem effectiveRankShift_ge_defect (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    walkMeanDefectEnergy ρ S hS k n ≤ effectiveRankShift ρ S hS k n ε := by
  dsimp [effectiveRankShift]
  have h : 0 ≤ ((n + 1 : ℕ) : ℝ) * ε := by positivity
  linarith [Real.sqrt_nonneg (2 * S.card / ((n + 1 : ℕ) : ℝ))]

omit [DiscreteMeasurableSpace G] [CompleteSpace E] in
/-- A proved mean-defect bound gives the manuscript's upper bound for the chosen shift. -/
theorem effectiveRankShift_le_of_defect_bound (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : walkMeanDefectEnergy ρ S hS k n ≤ 2 * (n : ℝ) ^ 2 * ε ^ 2 + ε) :
    effectiveRankShift ρ S hS k n ε ≤ Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) +
      2 * ((n + 1 : ℕ) : ℝ) * ε + 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * ε ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlin : ε ≤ ((n : ℝ) + 1) * ε := by nlinarith
  have hsq := mul_le_mul_of_nonneg_right
    (show 2 * (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 by nlinarith) (sq_nonneg ε)
  simp only [effectiveRankShift, Nat.cast_add, Nat.cast_one]
  linarith

variable [DecidableEq G]

/-- Average the actual inverse branch-mean bounds using the exact entropy increment. -/
theorem walkBranchMean_resolvent_average_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε θ : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) (hθ : 0 < θ)
    (hshift : Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε ≤ θ)
    (hsmall : (S.card : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ 1 / 2) :
    (∫ s, ⟪positiveResolvent (averagedWalkEnergy ρ S hS k (n + 1)) θ
        (walkBranchMean ρ S n k s), walkBranchMean ρ S n k s⟫_ℝ
      ∂(PMF.uniformOfFinset S hS).toMeasure) ≤
        6 * ((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) := by
  have hb (s : G) (hs : s ∈ S) :
      ⟪positiveResolvent (averagedWalkEnergy ρ S hS k (n + 1)) θ
        (walkBranchMean ρ S n k s), walkBranchMean ρ S n k s⟫_ℝ ≤
      6 * ((n + 1 : ℕ) : ℝ) * generatorDirectionalEntropy S hS (n + 1) s := by
    apply walkBranchMean_resolvent_le ρ S hS k n henergy hξ hθ hshift hs
    have h := generatorDirectionalEntropy_le_card_mul_increment S hS hsym h1 hgen (Nat.succ_pos n) hs
    exact h.trans (by simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hsmall)
  have havg : (S.card : ℝ)⁻¹ * ∑ s ∈ S, generatorDirectionalEntropy S hS (n + 1) s =
      generatorEntropy S hS (n + 1) - generatorEntropy S hS n := by
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
      generatorDirectionalEntropy_average S hS hsym h1 hgen (Nat.succ_pos n)
  rw [integral_uniform_generators, smul_eq_mul]
  calc (S.card : ℝ)⁻¹ * ∑ s ∈ S,
        ⟪positiveResolvent (averagedWalkEnergy ρ S hS k (n + 1)) θ
          (walkBranchMean ρ S n k s), walkBranchMean ρ S n k s⟫_ℝ
      ≤ (S.card : ℝ)⁻¹ * ∑ s ∈ S,
          6 * ((n + 1 : ℕ) : ℝ) * generatorDirectionalEntropy S hS (n + 1) s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (by positivity)
    _ = 6 * ((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) := by
      rw [← Finset.mul_sum, ← havg]
      ring

/-- The complete summed trace estimate, retaining the actual defect energy. -/
theorem walkEnergy_resolvent_trace_bound (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε θ : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) (hθ : 0 < θ)
    (hshift : Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε ≤ θ)
    (hsmall : (S.card : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ 1 / 2) :
    finiteRankTrace (positiveResolvent (averagedWalkEnergy ρ S hS k (n + 1)) θ *
      walkEnergyAt ρ S hS k 1) ≤
        12 * ((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) +
          2 * θ⁻¹ * walkMeanDefectEnergy ρ S hS k n := by
  have h := resolvent_secondMoment_add_trace_le _ (averagedWalkEnergy_positive ρ S hS k (n + 1))
    hθ (PMF.uniformOfFinset S hS) (by simp) (walkBranchMean ρ S n k)
    (fun s => ρ s k - k - walkBranchMean ρ S n k s)
  have he : (fun s => walkBranchMean ρ S n k s + (ρ s k - k - walkBranchMean ρ S n k s)) =
      (fun s => ρ s k - k) := by funext s; abel
  rw [he] at h
  have hE : pmfSecondMoment (PMF.uniformOfFinset S hS) (fun s => ρ s k - k) =
      walkEnergyAt ρ S hS k 1 := by simp [walkEnergyAt]
  rw [hE] at h
  have hm := walkBranchMean_resolvent_average_le ρ S hS hsym h1 hgen k n henergy hξ hθ hshift hsmall
  change _ ≤ 2 * _ + 2 * θ⁻¹ * walkMeanDefectEnergy ρ S hS k n at h
  linarith

/-- The explicit shift gives the effective-rank bound `14 max(N h_N,1)`. -/
theorem effectiveRankShift_trace_bound (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2)
    (hsmall : (S.card : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n) ≤ 1 / 2) :
    finiteRankTrace (positiveResolvent (averagedWalkEnergy ρ S hS k (n + 1))
        (effectiveRankShift ρ S hS k n ε) * walkEnergyAt ρ S hS k 1) ≤
      14 * max (((n + 1 : ℕ) : ℝ) * (generatorEntropy S hS (n + 1) - generatorEntropy S hS n)) 1 := by
  have hε : 0 ≤ ε := by nlinarith [sq_nonneg ‖orbitAverage ρ S k - k‖]
  have ht := effectiveRankShift_pos ρ S hS k n hε
  have he := effectiveRankShift_ge_defect ρ S hS k n hε
  have herr := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ht.le)
  rw [inv_mul_cancel₀ ht.ne'] at herr
  have h := walkEnergy_resolvent_trace_bound ρ S hS hsym h1 hgen k n henergy hξ ht
    (effectiveRankShift_ge_base ρ S hS k n ε) hsmall
  have hmax := le_max_left (((n + 1 : ℕ) : ℝ) *
    (generatorEntropy S hS (n + 1) - generatorEntropy S hS n)) (1 : ℝ)
  have hone := le_max_right (((n + 1 : ℕ) : ℝ) *
    (generatorEntropy S hS (n + 1) - generatorEntropy S hS n)) (1 : ℝ)
  nlinarith

end Vtlean.Finitary
