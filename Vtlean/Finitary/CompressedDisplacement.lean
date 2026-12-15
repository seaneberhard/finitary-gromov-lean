import Vtlean.Finitary.WordLeakage

/-! # Displacement estimates for orthogonal representations and their compressions -/

namespace Vtlean.Finitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bounded operator underlying an orthogonal transformation. -/
noncomputable def orthogonalOperator (T : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E :=
  T.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem orthogonalOperator_apply (T : E ≃ₗᵢ[ℝ] E) (x : E) :
    orthogonalOperator T x = T x := rfl

@[simp] theorem orthogonalOperator_one : orthogonalOperator (1 : E ≃ₗᵢ[ℝ] E) = 1 := rfl

@[simp] theorem orthogonalOperator_mul (T W : E ≃ₗᵢ[ℝ] E) :
    orthogonalOperator (T * W) = orthogonalOperator T * orthogonalOperator W := by
  ext x
  rfl

/-- Left multiplication by an orthogonal transformation preserves operator norm. -/
theorem orthogonalOperator_mul_norm (T : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E) :
    ‖orthogonalOperator T * A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro x
    simpa [mul_apply_eq_comp] using A.le_opNorm x
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa [mul_apply_eq_comp] using (orthogonalOperator T * A).le_opNorm x

/-- A difference from the identity has norm at most two, including the zero space. -/
theorem orthogonalOperator_sub_one_norm_le (T : E ≃ₗᵢ[ℝ] E) :
    ‖orthogonalOperator T - 1‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  simpa only [sub_apply, orthogonalOperator_apply,
    one_apply_eq_self, T.norm_map, two_mul] using norm_sub_le (T x) x

/-- Compression as an operator on the finite-dimensional subspace itself. -/
noncomputable def compressedOperator (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (A : E →L[ℝ] E) : U →L[ℝ] U :=
  U.orthogonalProjectionOnto.comp (A.comp U.subtypeL)

@[simp] theorem compressedOperator_apply (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (A : E →L[ℝ] E) (x : U) :
    compressedOperator U A x = U.orthogonalProjectionOnto (A x) := rfl

/-- Compressing a contraction produces an actual contraction on `U`. -/
theorem compressedOperator_norm_le (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (A : E →L[ℝ] E) : ‖compressedOperator U A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  exact (U.norm_orthogonalProjectionOnto_apply_le (A x)).trans (A.le_opNorm x)

/-- The internal compression controls the ambient operator with a projection on both sides. -/
theorem compressedOperator_difference_norm (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (A B : E →L[ℝ] E) :
    ‖U.starProjection * (A - B) * U.starProjection‖ ≤
      ‖compressedOperator U A - compressedOperator U B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (compressedOperator U A - compressedOperator U B))
  intro x
  have h := (compressedOperator U A - compressedOperator U B).le_opNorm
    (U.orthogonalProjectionOnto x)
  have he : ‖(U.starProjection * (A - B) * U.starProjection) x‖ =
      ‖(compressedOperator U A - compressedOperator U B) (U.orthogonalProjectionOnto x)‖ := by
    simp only [mul_apply_eq_comp, sub_apply, map_sub, compressedOperator_apply]
    rfl
  rw [he]
  exact h.trans (mul_le_mul_of_nonneg_left (U.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg _))

/-- Decomposing into compressed and leakage parts controls the full difference on `U`. -/
theorem difference_projection_norm_le (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (A B : E →L[ℝ] E) :
    ‖(A - B) * U.starProjection‖ ≤
      ‖compressedOperator U A - compressedOperator U B‖ +
        ‖projectionLeakage U A‖ + ‖projectionLeakage U B‖ := by
  have he : (A - B) * U.starProjection = U.starProjection * (A - B) * U.starProjection +
      projectionLeakage U A - projectionLeakage U B := by
    simp only [projectionLeakage]
    noncomm_ring
  rw [he]
  calc _ ≤ ‖U.starProjection * (A - B) * U.starProjection + projectionLeakage U A‖ +
        ‖projectionLeakage U B‖ := norm_sub_le _ _
    _ ≤ (‖U.starProjection * (A - B) * U.starProjection‖ + ‖projectionLeakage U A‖) +
        ‖projectionLeakage U B‖ := by
          linarith [norm_add_le (U.starProjection * (A - B) * U.starProjection) (projectionLeakage U A)]
    _ ≤ _ := by linarith [compressedOperator_difference_norm U A B]

/-- Passing from a pair of operators to their quotient does not change displacement norm. -/
theorem orthogonal_quotient_displacement_norm (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T W : E ≃ₗᵢ[ℝ] E) :
    ‖(orthogonalOperator (T⁻¹ * W) - 1) * U.starProjection‖ =
      ‖(orthogonalOperator W - orthogonalOperator T) * U.starProjection‖ := by
  have he : (orthogonalOperator (T⁻¹ * W) - 1) * U.starProjection =
      orthogonalOperator T⁻¹ * ((orthogonalOperator W - orthogonalOperator T) * U.starProjection) := by
    rw [orthogonalOperator_mul]
    have hinv : orthogonalOperator T⁻¹ * orthogonalOperator T = 1 := by
      rw [← orthogonalOperator_mul, inv_mul_cancel, orthogonalOperator_one]
    calc _ = (orthogonalOperator T⁻¹ * orthogonalOperator W -
        orthogonalOperator T⁻¹ * orthogonalOperator T) * U.starProjection := by rw [hinv]
      _ = _ := by noncomm_ring
  rw [he, orthogonalOperator_mul_norm]

/-- Inversion preserves displacement on the fixed compressed subspace. -/
theorem orthogonal_inverse_displacement_norm (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T : E ≃ₗᵢ[ℝ] E) :
    ‖(orthogonalOperator T⁻¹ - 1) * U.starProjection‖ =
      ‖(orthogonalOperator T - 1) * U.starProjection‖ := by
  have h := orthogonal_quotient_displacement_norm U T 1
  simpa only [mul_one, orthogonalOperator_one, sub_mul, one_mul, norm_sub_rev] using h

/-- Transporting the input through an orthogonal map costs at most twice its leakage. -/
theorem orthogonal_displacement_transport_le (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T W : E ≃ₗᵢ[ℝ] E) :
    ‖(orthogonalOperator T - 1) * orthogonalOperator W * U.starProjection‖ ≤
      ‖(orthogonalOperator T - 1) * U.starProjection‖ +
        2 * ‖projectionLeakage U (orthogonalOperator W)‖ := by
  let A := orthogonalOperator T - 1
  let B := orthogonalOperator W
  let Q := U.starProjection
  have he : A * B * Q = A * Q * B * Q + A * projectionLeakage U B := by
    dsimp [Q]
    rw [projectionLeakage]
    noncomm_ring
  change ‖A * B * Q‖ ≤ ‖A * Q‖ + 2 * ‖projectionLeakage U B‖
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · calc ‖A * Q * B * Q‖
        ≤ ‖A * Q * B‖ := (norm_mul_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) U.starProjection_norm_le)
      _ ≤ ‖A * Q‖ := (norm_mul_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (orthogonal_operator_norm_le_one W))
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (orthogonalOperator_sub_one_norm_le T) (norm_nonneg _))

/-- Right conjugation has the exact one-sided leakage cost used in the manuscript. -/
theorem orthogonal_conjugate_displacement_le (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T W : E ≃ₗᵢ[ℝ] E) :
    ‖(orthogonalOperator (W⁻¹ * T * W) - 1) * U.starProjection‖ ≤
      ‖(orthogonalOperator T - 1) * U.starProjection‖ +
        2 * ‖projectionLeakage U (orthogonalOperator W)‖ := by
  have he : (orthogonalOperator (W⁻¹ * T * W) - 1) * U.starProjection =
      orthogonalOperator W⁻¹ * ((orthogonalOperator T - 1) * orthogonalOperator W * U.starProjection) := by
    simp only [orthogonalOperator_mul]
    have hinv : orthogonalOperator W⁻¹ * orthogonalOperator W = 1 := by
      rw [← orthogonalOperator_mul, inv_mul_cancel, orthogonalOperator_one]
    calc _ = (orthogonalOperator W⁻¹ * orthogonalOperator T * orthogonalOperator W -
        orthogonalOperator W⁻¹ * orthogonalOperator W) * U.starProjection := by rw [hinv]
      _ = _ := by noncomm_ring
  rw [he, orthogonalOperator_mul_norm]
  exact orthogonal_displacement_transport_le U T W

end Vtlean.Finitary
