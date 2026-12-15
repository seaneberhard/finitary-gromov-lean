import Vtlean.Finitary.RegularizedComparison

/-!
# The bounded inverse of a positively regularized operator

Coercivity constructs an actual inverse on the full Hilbert space. No finite
ambient dimension or replacement inverse assumptions are used.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual ring inverse; all inverse laws below prove the unit hypothesis. -/
noncomputable def positiveResolvent (A : E →L[ℝ] E) (θ : ℝ) : E →L[ℝ] E :=
  Ring.inverse (A + θ • (1 : E →L[ℝ] E))

omit [CompleteSpace E] in
theorem regularized_inner_ge (A : E →L[ℝ] E) (hA : A.IsPositive) (θ : ℝ) (v : E) :
    θ * ‖v‖ ^ 2 ≤ ⟪(A + θ • (1 : E →L[ℝ] E)) v, v⟫_ℝ := by
  have h := hA.inner_nonneg_left v
  simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
  change θ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ + θ * ⟪v, v⟫_ℝ
  rw [real_inner_self_eq_norm_sq]
  linarith

/-- Strict positive regularization makes the operator invertible in any Hilbert dimension. -/
theorem regularized_isUnit (A : E →L[ℝ] E) (hA : A.IsPositive) {θ : ℝ} (hθ : 0 < θ) :
    IsUnit (A + θ • (1 : E →L[ℝ] E)) := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
    (c := ⟨θ, hθ.le⟩) (show (0 : ℝ≥0) < ⟨θ, hθ.le⟩ from hθ)
  intro v
  have h := regularized_inner_ge A hA θ v
  change ‖v‖ ^ 2 * θ ≤ ‖⟪(A + θ • (1 : E →L[ℝ] E)) v, v⟫_ℝ‖
  rw [Real.norm_eq_abs, mul_comm]
  exact h.trans (le_abs_self _)

/-- Right-inverse identity on actual vectors. -/
theorem regularized_apply_positiveResolvent (A : E →L[ℝ] E) (hA : A.IsPositive)
    {θ : ℝ} (hθ : 0 < θ) (v : E) :
    (A + θ • (1 : E →L[ℝ] E)) (positiveResolvent A θ v) = v := by
  have h := congrArg (fun T : E →L[ℝ] E => T v)
    (Ring.mul_inverse_cancel _ (regularized_isUnit A hA hθ))
  exact h

/-- Left-inverse identity on actual vectors. -/
theorem positiveResolvent_apply_regularized (A : E →L[ℝ] E) (hA : A.IsPositive)
    {θ : ℝ} (hθ : 0 < θ) (v : E) :
    positiveResolvent A θ ((A + θ • (1 : E →L[ℝ] E)) v) = v := by
  have h := congrArg (fun T : E →L[ℝ] E => T v)
    (Ring.inverse_mul_cancel _ (regularized_isUnit A hA hθ))
  exact h

/-- The inverse is positive, proved using the actual inverse identity. -/
theorem positiveResolvent_positive (A : E →L[ℝ] E) (hA : A.IsPositive)
    {θ : ℝ} (hθ : 0 < θ) : (positiveResolvent A θ).IsPositive := by
  have hM := hA.add (ContinuousLinearMap.isPositive_one.smul_of_nonneg hθ.le)
  constructor
  · exact hM.isSelfAdjoint.ringInverse.isSymmetric
  · intro v
    have h := hM.inner_nonneg_left (positiveResolvent A θ v)
    rw [regularized_apply_positiveResolvent A hA hθ] at h
    change 0 ≤ ⟪positiveResolvent A θ v, v⟫_ℝ
    rwa [real_inner_comm] at h

/-- Coercivity bounds the inverse operator norm by `1/θ`. -/
theorem positiveResolvent_norm_le (A : E →L[ℝ] E) (hA : A.IsPositive)
    {θ : ℝ} (hθ : 0 < θ) : ‖positiveResolvent A θ‖ ≤ θ⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hθ.le)
  intro v
  by_cases hz : positiveResolvent A θ v = 0
  · simp only [hz, norm_zero]
    positivity
  have hnorm : 0 < ‖positiveResolvent A θ v‖ := norm_pos_iff.mpr hz
  have h := regularized_inner_ge A hA θ (positiveResolvent A θ v)
  rw [regularized_apply_positiveResolvent A hA hθ] at h
  have hi := real_inner_le_norm v (positiveResolvent A θ v)
  have hb : θ * ‖positiveResolvent A θ v‖ ≤ ‖v‖ := by
    apply (mul_le_mul_iff_of_pos_right hnorm).mp
    nlinarith
  rw [inv_mul_eq_div, le_div_iff₀ hθ]
  nlinarith

theorem positiveResolvent_inner_le (A : E →L[ℝ] E) (hA : A.IsPositive)
    {θ : ℝ} (hθ : 0 < θ) (v : E) :
    ⟪positiveResolvent A θ v, v⟫_ℝ ≤ θ⁻¹ * ‖v‖ ^ 2 :=
  (inner_apply_le_opNorm_sq _ v).trans
    (mul_le_mul_of_nonneg_right (positiveResolvent_norm_le A hA hθ) (sq_nonneg ‖v‖))

/-- Testing a rank-one comparison at the inverse image gives the resolvent bound. -/
theorem positiveResolvent_rankOne_bound (A : E →L[ℝ] E) (hA : A.IsPositive)
    {θ a : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a) (c : E)
    (hc : (a • (A + θ • (1 : E →L[ℝ] E)) - rankOne ℝ c c).IsPositive) :
    ⟪positiveResolvent A θ c, c⟫_ℝ ≤ a := by
  have ht := (positiveResolvent_positive A hA hθ).inner_nonneg_left c
  have h := hc.inner_nonneg_left (positiveResolvent A θ c)
  simp only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left,
    regularized_apply_positiveResolvent A hA hθ, rankOne_apply] at h
  nlinarith [real_inner_comm c (positiveResolvent A θ c)]

/-- Increasing the regularization preserves the inverse test of a rank-one bound. -/
theorem positiveResolvent_rankOne_bound_of_le (A : E →L[ℝ] E) (hA : A.IsPositive)
    {α θ a : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a) (hαθ : α ≤ θ) (c : E)
    (hc : (a • (A + α • (1 : E →L[ℝ] E)) - rankOne ℝ c c).IsPositive) :
    ⟪positiveResolvent A θ c, c⟫_ℝ ≤ a := by
  have ht := (positiveResolvent_positive A hA hθ).inner_nonneg_left c
  have h := hc.inner_nonneg_left (positiveResolvent A θ c)
  have hm := congrArg (fun x : E => ⟪x, positiveResolvent A θ c⟫_ℝ)
    (regularized_apply_positiveResolvent A hA hθ c)
  simp only [sub_apply, smul_apply, add_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, rankOne_apply] at h hm
  change ⟪A (positiveResolvent A θ c), positiveResolvent A θ c⟫_ℝ +
    θ * ⟪positiveResolvent A θ c, positiveResolvent A θ c⟫_ℝ =
    ⟪c, positiveResolvent A θ c⟫_ℝ at hm
  change 0 ≤ a * (⟪A (positiveResolvent A θ c), positiveResolvent A θ c⟫_ℝ +
    α * ⟪positiveResolvent A θ c, positiveResolvent A θ c⟫_ℝ) -
    ⟪c, positiveResolvent A θ c⟫_ℝ * ⟪c, positiveResolvent A θ c⟫_ℝ at h
  have he := mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hαθ)
    (show 0 ≤ ⟪positiveResolvent A θ c, positiveResolvent A θ c⟫_ℝ from real_inner_self_nonneg))
  have hm' := congrArg (a * ·) hm
  nlinarith [real_inner_comm c (positiveResolvent A θ c)]

omit [CompleteSpace E] in
/-- The positive quadratic form obeys the two-term bound used for mean defects. -/
theorem positive_inner_add_le (A : E →L[ℝ] E) (hA : A.IsPositive) (v w : E) :
    ⟪A (v + w), v + w⟫_ℝ ≤ 2 * ⟪A v, v⟫_ℝ + 2 * ⟪A w, w⟫_ℝ := by
  have h := hA.inner_nonneg_left (v - w)
  simp only [map_sub, inner_sub_left, inner_sub_right] at h
  simp only [map_add, inner_add_left, inner_add_right]
  linarith

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The regularized inverse bound for the actual branch means, for any larger positive shift. -/
theorem walkBranchMean_resolvent_le (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (n : ℕ)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {ε θ : ℝ} (hξ : ‖orbitAverage ρ S k - k‖ ^ 2 ≤ ε / 2) (hθ : 0 < θ)
    (hshift : Real.sqrt (2 * S.card / ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) * ε ≤ θ)
    {s : G} (hs : s ∈ S) (hD : generatorDirectionalEntropy S hS (n + 1) s ≤ 1 / 2) :
    ⟪positiveResolvent (averagedWalkEnergy ρ S hS k (n + 1)) θ
        (walkBranchMean ρ S n k s), walkBranchMean ρ S n k s⟫_ℝ ≤
      6 * ((n + 1 : ℕ) : ℝ) * generatorDirectionalEntropy S hS (n + 1) s := by
  apply positiveResolvent_rankOne_bound_of_le _ (averagedWalkEnergy_positive ρ S hS k (n + 1))
    hθ (mul_nonneg (show 0 ≤ 6 * ((n + 1 : ℕ) : ℝ) by positivity)
      (generatorDirectionalEntropy_nonneg S hS (Nat.succ_pos n) hs)) hshift
  exact walkBranchMean_regularized_comparison ρ S hS k n henergy hξ hs hD

end Vtlean.Finitary
