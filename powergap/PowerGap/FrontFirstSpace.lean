/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontAngleMotion

/-! The range of a projection on the first slot, and its movement under tensor rotation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 120000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule ContinuousLinearMap InnerProductSpace TensorProduct
variable [FiniteDimensional ℝ E] {P Q C : Submodule ℝ E}
    {W M O Z T : E →L[ℝ] E} {a b μ ε α : ℝ} {r t : ℕ}


variable [FiniteDimensional ℝ F] {R₀ : Rot E} {S₀ : Rot F}
    {T₀ Y₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}


def firstSpace (P : Submodule ℝ E) (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : Submodule ℝ (E ⊗[ℝ] F) where
  carrier := {T | ∀ y, mat T y ∈ P}
  zero_mem' y := by simp
  add_mem' {x y} a b w := by rw [map_add,add_apply];exact P.add_mem (a w) (b w)
  smul_mem' r x a w := by rw [map_smul,smul_apply];exact P.smul_mem _ (a w)

theorem first_space_apply (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :
    (firstSpace P F).starProjection X = firstOp P.starProjection X := by
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · intro y
    rw [first_apply]
    exact proj_mem _ _
  intro W h
  have c : firstOp P.starProjection W = W := by
    apply mat_injective
    ext y
    rw [first_apply,starProjection_eq_self_iff.mpr (h y)]
  rw [inner_sub_left,first_move,c,sub_self]

theorem first_space_orth (h : T₀ ∈ (firstSpace P F)ᗮ) (v : F) : mat T₀ v ∈ Pᗮ := by
  rw [← starProjection_apply_eq_zero_iff,first_space_apply] at h
  rw [← starProjection_apply_eq_zero_iff,← first_apply,h,map_zero,zero_apply]

theorem first_space_equiv (h : commError P.starProjection R₀ ≤ ε)
    (S₀ : Rot F) (X : E ⊗[ℝ] F) :
    ‖(firstSpace P F).starProjection (congrIsometry R₀ S₀ X) -
        congrIsometry R₀ S₀ ((firstSpace P F).starProjection X)‖ ≤ ε*‖X‖ := by
  rw [first_space_apply,first_space_apply,first_interchange]
  refine (first_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)


end Front
end BGT.Gap.Power.Rotations
