/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Median

/-! Transporting operators through an isometric embedding and extending by zero on the orthogonal complement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F]

abbrev inc (L : E →ₗᵢ[ℝ] F) : E →L[ℝ] F := L.toContinuousLinearMap
abbrev down (L : E →ₗᵢ[ℝ] F) : F →L[ℝ] E := adjoint (inc L)
def liftOp (L : E →ₗᵢ[ℝ] F) (D : E →L[ℝ] E) : F →L[ℝ] F :=
  (inc L).comp (D.comp (down L))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem inc_norm (L : E →ₗᵢ[ℝ] F) : ‖inc L‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v => by
    change ‖L v‖ ≤ _
    rw [L.norm_map,one_mul]

theorem down_norm (L : E →ₗᵢ[ℝ] F) : ‖down L‖ ≤ 1 := by
  rw [down,adjoint.norm_map]
  exact inc_norm L

theorem down_le (L : E →ₗᵢ[ℝ] F) (v : F) : ‖down L v‖ ≤ ‖v‖ :=
  ((down L).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (down_norm L))

@[simp] theorem down_on (L : E →ₗᵢ[ℝ] F) (v : E) : down L (L v) = v :=
  DFunLike.congr_fun L.adjoint_comp_self v

theorem lift_apply (L : E →ₗᵢ[ℝ] F) (D : E →L[ℝ] E) (v : F) :
    liftOp L D v = L (D (down L v)) := rfl

@[simp] theorem lift_on (L : E →ₗᵢ[ℝ] F) (D : E →L[ℝ] E) (v : E) :
    liftOp L D (L v) = L (D v) := by rw [lift_apply,down_on]

theorem lift_norm (L : E →ₗᵢ[ℝ] F) (D : E →L[ℝ] E) :
    ‖liftOp L D‖ ≤ ‖D‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [lift_apply,L.norm_map]
  exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (down_le L _) (norm_nonneg _))

theorem lift_mul (L : E →ₗᵢ[ℝ] F) (D H : E →L[ℝ] E) :
    liftOp L (D * H) = liftOp L D * liftOp L H := by
  ext v
  change L (D (H (down L v))) = L (D (down L (L (H (down L v)))))
  rw [down_on]

theorem lift_adjoint (L : E →ₗᵢ[ℝ] F) (D : E →L[ℝ] E) :
    adjoint (liftOp L D) = liftOp L (adjoint D) := by
  rw [liftOp,adjoint_comp,adjoint_comp,down,adjoint_adjoint]
  rfl

theorem lift_projection (L : E →ₗᵢ[ℝ] F) (P : Submodule ℝ E) :
    liftOp L P.starProjection = (P.map L.toLinearMap).starProjection := by
  ext v
  symm
  refine eq_starProjection_of_mem_orthogonal
    (Submodule.mem_map.mpr ⟨_,P.starProjection_apply_mem (down L v),rfl⟩) ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
  change ⟪inc L y, v - inc L (P.starProjection (down L v))⟫ = 0
  rw [inner_sub_right,← adjoint_inner_right,← adjoint_inner_right]
  change ⟪y,down L v⟫ - ⟪y,down L (L (P.starProjection (down L v)))⟫ = 0
  rw [down_on,← inner_sub_right]
  exact sub_starProjection_mem_orthogonal (K := P) _ _ hy

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem map_rank (L : E →ₗᵢ[ℝ] F) (P : Submodule ℝ E) :
    finrank ℝ (P.map L.toLinearMap) = finrank ℝ P :=
  (Submodule.equivMapOfInjective L.toLinearMap L.injective P).finrank_eq.symm

end BGT.Gap.Power.Rotations
