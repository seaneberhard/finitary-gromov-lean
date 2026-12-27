/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFirstSpace

/-! Project to the intersection of the two kernels. The norm and the movement costs are uniform. -/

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


def jointPart (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :=
  (L ⊔ firstSpace P F)ᗮ.starProjection X

theorem joint_left (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :
    jointPart L P X ∈ Lᗮ :=
  orthogonal_le le_sup_left (proj_mem _ _)

theorem joint_right (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E)
    (X : E ⊗[ℝ] F) (v : F) : mat (jointPart L P X) v ∈ Pᗮ :=
  first_space_orth (orthogonal_le le_sup_right (proj_mem _ _)) v

theorem joint_norm (L : Submodule ℝ (E ⊗[ℝ] F)) (P : Submodule ℝ E) (X : E ⊗[ℝ] F) :
    ‖jointPart L P X‖ ≤ ‖X‖ := norm_starProjection_apply_le _ _

theorem joint_close (g : Angled L₀ (firstSpace P F)) (X : E ⊗[ℝ] F) :
    ‖X-jointPart L₀ P X‖ ≤ 3*‖L₀.starProjection X‖ + 2*‖firstOp P.starProjection X‖ := by
  rw [jointPart,starProjection_orthogonal_val,sub_sub_cancel,← first_space_apply]
  exact g.total X

theorem joint_move (g : Angled L₀ (firstSpace P F))
    (c : ∀ x, L₀.starProjection (congrIsometry R₀ S₀ x) =
      congrIsometry R₀ S₀ (L₀.starProjection x))
    (d : commError P.starProjection R₀ ≤ ε) (X : E ⊗[ℝ] F) (en : ‖X‖ ≤ 1) :
    ‖jointPart L₀ P X - congrIsometry R₀ S₀ (jointPart L₀ P X)‖ ≤
      ‖X - congrIsometry R₀ S₀ X‖ + 4*ε := by
  have ep := (commError_nonneg _ _).trans d
  exact (g.motion c (first_space_equiv d S₀) ep X).trans
    (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) en))


end Front
end BGT.Gap.Power.Rotations
