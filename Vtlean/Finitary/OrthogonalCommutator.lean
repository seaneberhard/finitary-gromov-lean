import Vtlean.Finitary.CompressedDisplacement

/-! # Quadratic commutator displacement with explicit leakage

The product `T⁻¹ * W⁻¹ * T * W` follows the manuscript's commutator
convention. Its inverse-generator version is mathlib's `T * W * T⁻¹ * W⁻¹`.
-/

namespace Vtlean.Finitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The product of two displacements is quadratic up to leakage of the second map. -/
theorem orthogonal_displacement_product_le (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T W : E ≃ₗᵢ[ℝ] E) :
    ‖(orthogonalOperator T - 1) * (orthogonalOperator W - 1) * U.starProjection‖ ≤
      ‖(orthogonalOperator T - 1) * U.starProjection‖ *
        ‖(orthogonalOperator W - 1) * U.starProjection‖ +
      2 * ‖projectionLeakage U (orthogonalOperator W)‖ := by
  let A := orthogonalOperator T - 1
  let B := orthogonalOperator W - 1
  let Q := U.starProjection
  have hQ : Q * Q = Q := U.isIdempotentElem_starProjection.eq
  have hb : B * Q = Q * (B * Q) + projectionLeakage U (orthogonalOperator W) := by
    dsimp [B]
    rw [projectionLeakage]
    change (orthogonalOperator W - 1) * Q =
      Q * ((orthogonalOperator W - 1) * Q) + (1 - Q) * orthogonalOperator W * Q
    calc _ = orthogonalOperator W * Q - Q := by noncomm_ring
      _ = orthogonalOperator W * Q - Q * Q := by rw [hQ]
      _ = _ := by noncomm_ring
  have he : A * B * Q = (A * Q) * (B * Q) + A * projectionLeakage U (orthogonalOperator W) := by
    calc _ = A * (B * Q) := mul_assoc _ _ _
      _ = A * (Q * (B * Q) + projectionLeakage U (orthogonalOperator W)) := congrArg (fun K => A * K) hb
      _ = _ := by noncomm_ring
  change ‖A * B * Q‖ ≤ ‖A * Q‖ * ‖B * Q‖ + 2 * ‖projectionLeakage U (orthogonalOperator W)‖
  rw [he]
  apply (norm_add_le _ _).trans
  exact add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (orthogonalOperator_sub_one_norm_le T) (norm_nonneg _)))

/-- The manuscript's commutator has quadratic displacement and linear leakage error. -/
theorem orthogonal_commutator_displacement_le (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (T W : E ≃ₗᵢ[ℝ] E) :
    ‖(orthogonalOperator (T⁻¹ * W⁻¹ * T * W) - 1) * U.starProjection‖ ≤
      2 * ‖(orthogonalOperator T - 1) * U.starProjection‖ *
        ‖(orthogonalOperator W - 1) * U.starProjection‖ +
      2 * ‖projectionLeakage U (orthogonalOperator T)‖ +
      2 * ‖projectionLeakage U (orthogonalOperator W)‖ := by
  let A := orthogonalOperator T
  let B := orthogonalOperator W
  let C := orthogonalOperator (T⁻¹ * W⁻¹)
  have hinv : C * (B * A) = 1 := by
    dsimp [A, B, C]
    rw [← orthogonalOperator_mul, ← orthogonalOperator_mul]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, orthogonalOperator_one]
  have he : orthogonalOperator (T⁻¹ * W⁻¹ * T * W) - 1 =
      C * ((A - 1) * (B - 1) - (B - 1) * (A - 1)) := by
    change (C * A) * B - 1 = _
    calc _ = (C * A) * B - C * (B * A) := by rw [hinv]
      _ = _ := by noncomm_ring
  rw [he, mul_assoc, orthogonalOperator_mul_norm]
  have he' : ((A - 1) * (B - 1) - (B - 1) * (A - 1)) * U.starProjection =
      (A - 1) * (B - 1) * U.starProjection - (B - 1) * (A - 1) * U.starProjection := sub_mul _ _ _
  rw [he']
  have htw := orthogonal_displacement_product_le U T W
  have hwt := orthogonal_displacement_product_le U W T
  have hsub := norm_sub_le ((A - 1) * (B - 1) * U.starProjection)
    ((B - 1) * (A - 1) * U.starProjection)
  dsimp [A, B] at hsub ⊢
  nlinarith

/-- Conjugated commutators have the additional cost of twice the conjugator leakage. -/
theorem orthogonal_conjugated_commutator_displacement_le
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] (T W Z : E ≃ₗᵢ[ℝ] E) :
    ‖(orthogonalOperator (Z⁻¹ * (T⁻¹ * W⁻¹ * T * W) * Z) - 1) * U.starProjection‖ ≤
      2 * ‖(orthogonalOperator T - 1) * U.starProjection‖ *
        ‖(orthogonalOperator W - 1) * U.starProjection‖ +
      2 * ‖projectionLeakage U (orthogonalOperator T)‖ +
      2 * ‖projectionLeakage U (orthogonalOperator W)‖ +
      2 * ‖projectionLeakage U (orthogonalOperator Z)‖ := by
  have hc := orthogonal_conjugate_displacement_le U (T⁻¹ * W⁻¹ * T * W) Z
  have hab := orthogonal_commutator_displacement_le U T W
  linarith

end Vtlean.Finitary
