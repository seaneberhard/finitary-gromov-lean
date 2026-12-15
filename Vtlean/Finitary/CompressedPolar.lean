import Vtlean.Finitary.FinitePolar
import Vtlean.Finitary.ProjectionMovement

/-! # Orthogonal polar factors of compressed isometries

The actual orthogonal compression has Gram defect equal to squared leakage.
Finite-dimensional polar construction controls its error quadratically; inverse
leakage controls the other block and hence the full projected action.
-/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def orthogonalCompression (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (T : E ≃ₗᵢ[ℝ] E) : V →L[ℝ] V :=
  V.orthogonalProjectionOnto.comp (T : E →L[ℝ] E) |>.comp V.subtypeL

omit [CompleteSpace E] in
theorem orthogonalCompression_apply (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (T : E ≃ₗᵢ[ℝ] E) (v : V) :
    orthogonalCompression V T v = V.orthogonalProjectionOnto (T v) := rfl

omit [CompleteSpace E] in
theorem orthogonalCompression_norm_apply_le (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (T : E ≃ₗᵢ[ℝ] E) (v : V) : ‖orthogonalCompression V T v‖ ≤ ‖v‖ := by
  exact (V.norm_orthogonalProjectionOnto_apply_le (T v)).trans_eq (T.norm_map v)

omit [CompleteSpace E] in
/-- Pythagoras gives the exact squared Gram defect of the actual compression. -/
theorem orthogonalCompression_pythagorean (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (T : E ≃ₗᵢ[ℝ] E) (v : V) :
    ‖orthogonalCompression V T v‖ ^ 2 +
      ‖projectionLeakage V (T : E →L[ℝ] E) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hl : projectionLeakage V (T : E →L[ℝ] E) v =
      T v - V.starProjection (T v) := by
    simp only [projectionLeakage, mul_apply_eq_comp,
      V.starProjection_mem_subspace_eq_self, sub_apply, one_apply_eq_self]
    rfl
  have h := V.norm_sq_eq_add_norm_sq_starProjection (T v)
  rw [Submodule.starProjection_orthogonal', sub_apply, one_apply_eq_self, T.norm_map] at h
  rw [hl]
  exact h.symm

omit [CompleteSpace E] in
/-- The orthogonal polar factor is constructed from the actual compression;
its error is at most the square of the leakage bound. -/
theorem orthogonalCompression_exists_polar (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (T : E ≃ₗᵢ[ℝ] E) {δ : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 2)
    (hleak : ‖projectionLeakage V (T : E →L[ℝ] E)‖ ≤ δ) :
    ∃ O : V ≃ₗᵢ[ℝ] V,
      ((O : V →L[ℝ] V).adjoint.comp (orthogonalCompression V T)).IsPositive ∧
        ‖orthogonalCompression V T - (O : V →L[ℝ] V)‖ ≤ δ ^ 2 := by
  apply exists_orthogonal_polar_of_norm_bounds (orthogonalCompression V T)
    (sq_nonneg δ) (by nlinarith)
  · intro v
    have hp := orthogonalCompression_pythagorean V T v
    have hl := ((projectionLeakage V (T : E →L[ℝ] E)).le_opNorm (v : E)).trans
      (mul_le_mul_of_nonneg_right hleak (norm_nonneg (v : E)))
    have hs := pow_le_pow_left₀ (norm_nonneg _) hl 2
    simp only [mul_pow, Submodule.norm_coe] at hs
    nlinarith
  · intro v
    exact pow_le_pow_left₀ (norm_nonneg _) (orthogonalCompression_norm_apply_le V T v) 2

/-- Adjoint duality turns leakage of the inverse isometry into the norm bound
for the opposite projected block. -/
theorem orthogonalProjection_coleakage_norm_le (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (T : E ≃ₗᵢ[ℝ] E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hleak : ‖projectionLeakage V (T.symm : E →L[ℝ] E)‖ ≤ δ) :
    ‖V.orthogonalProjectionOnto.comp (T : E →L[ℝ] E) |>.comp (1 - V.starProjection)‖ ≤ δ := by
  let L := V.orthogonalProjectionOnto.comp (T : E →L[ℝ] E) |>.comp (1 - V.starProjection)
  have hsub : (1 - V.starProjection).adjoint = 1 - V.starProjection := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, V.starProjection_isSymmetric.clm_adjoint_eq]
  have hadj : L.adjoint = (projectionLeakage V (T.symm : E →L[ℝ] E)).comp V.subtypeL := by
    dsimp only [L]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hsub,
      LinearIsometryEquiv.adjoint_eq_symm, V.adjoint_orthogonalProjectionOnto]
    ext v
    simp only [projectionLeakage, mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    change (1 - V.starProjection) (T.symm v) =
      (1 - V.starProjection) (T.symm (V.starProjection (v : E)))
    rw [V.starProjection_mem_subspace_eq_self]
  change ‖L‖ ≤ δ
  rw [← ContinuousLinearMap.adjoint.norm_map L, hadj]
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro v
  exact ((projectionLeakage V (T.symm : E →L[ℝ] E)).le_opNorm (v : E)).trans
    (mul_le_mul_of_nonneg_right hleak (norm_nonneg (v : E)))

/-- The quadratic compressed error and the inverse leakage control the full
projected operator, with explicit bound `δ²+δ`. -/
theorem orthogonalCompression_polar_full_error (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (T : E ≃ₗᵢ[ℝ] E) (O : V ≃ₗᵢ[ℝ] V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpolar : ‖orthogonalCompression V T - (O : V →L[ℝ] V)‖ ≤ δ ^ 2)
    (hinv : ‖projectionLeakage V (T.symm : E →L[ℝ] E)‖ ≤ δ) :
    ‖(O : V →L[ℝ] V).comp V.orthogonalProjectionOnto -
      V.orthogonalProjectionOnto.comp (T : E →L[ℝ] E)‖ ≤ δ ^ 2 + δ := by
  have hco := orthogonalProjection_coleakage_norm_le V T hδ hinv
  have hOp : ‖(O : V →L[ℝ] V) - orthogonalCompression V T‖ ≤ δ ^ 2 := by
    rwa [norm_sub_rev]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have he : ((O : V →L[ℝ] V).comp V.orthogonalProjectionOnto -
      V.orthogonalProjectionOnto.comp (T : E →L[ℝ] E)) x =
      ((O : V →L[ℝ] V) - orthogonalCompression V T) (V.orthogonalProjectionOnto x) -
        (V.orthogonalProjectionOnto.comp (T : E →L[ℝ] E) |>.comp (1 - V.starProjection)) x := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, orthogonalCompression_apply,
      one_apply_eq_self, map_sub]
    change O (V.orthogonalProjectionOnto x) - V.orthogonalProjectionOnto (T x) =
      (O (V.orthogonalProjectionOnto x) - V.orthogonalProjectionOnto (T (V.starProjection x))) -
        (V.orthogonalProjectionOnto (T x) - V.orthogonalProjectionOnto (T (V.starProjection x)))
    abel
  rw [he]
  calc
    _ ≤ ‖((O : V →L[ℝ] V) - orthogonalCompression V T) (V.orthogonalProjectionOnto x)‖ +
        ‖(V.orthogonalProjectionOnto.comp (T : E →L[ℝ] E) |>.comp (1 - V.starProjection)) x‖ :=
      norm_sub_le _ _
    _ ≤ δ ^ 2 * ‖x‖ + δ * ‖x‖ := add_le_add
      ((((O : V →L[ℝ] V) - orthogonalCompression V T).le_opNorm
        (V.orthogonalProjectionOnto x)).trans
          (mul_le_mul_of_nonneg_right hOp (norm_nonneg _)) |>.trans
          (mul_le_mul_of_nonneg_left (V.norm_orthogonalProjectionOnto_apply_le x) (sq_nonneg δ)))
      (((V.orthogonalProjectionOnto.comp (T : E →L[ℝ] E) |>.comp (1 - V.starProjection)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hco (norm_nonneg x)))
    _ = _ := by ring

/-- Both leakage blocks give an actual polar factor with the full error `2δ`.
The ambient representation can remain infinite-dimensional. -/
theorem orthogonalCompression_exists_polar_full_error
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (T : E ≃ₗᵢ[ℝ] E)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 2)
    (hleak : ‖projectionLeakage V (T : E →L[ℝ] E)‖ ≤ δ)
    (hinv : ‖projectionLeakage V (T.symm : E →L[ℝ] E)‖ ≤ δ) :
    ∃ O : V ≃ₗᵢ[ℝ] V,
      ((O : V →L[ℝ] V).adjoint.comp (orthogonalCompression V T)).IsPositive ∧
      ‖orthogonalCompression V T - (O : V →L[ℝ] V)‖ ≤ δ ^ 2 ∧
      ‖(O : V →L[ℝ] V).comp V.orthogonalProjectionOnto -
        V.orthogonalProjectionOnto.comp (T : E →L[ℝ] E)‖ ≤ 2 * δ := by
  obtain ⟨O, hpos, hp⟩ := orthogonalCompression_exists_polar V T hδ hδsmall hleak
  refine ⟨O, hpos, hp, ?_⟩
  exact (orthogonalCompression_polar_full_error V T O hδ hp hinv).trans (by nlinarith)

end Vtlean.Finitary
