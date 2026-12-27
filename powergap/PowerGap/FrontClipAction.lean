/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontScreenedTriple

/-! Move a projection through the two tensor factors without any loss depending on dimension. -/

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


variable [FiniteDimensional ℝ F]

theorem front_error (A : E →L[ℝ] E) (h : ‖A‖ ≤ 1) (V : Rot E) (U : Rot F)
    (X Y : E ⊗[ℝ] F) :
    ‖firstOp A X - congrIsometry V U (firstOp A Y)‖ ≤
      ‖X-congrIsometry V U Y‖ + commError A V * ‖Y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (firstOp A (congrIsometry V U Y)) _).trans ?_
  rw [← first_sub,first_interchange]
  exact add_le_add ((first_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h))
    ((first_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map];rfl))

omit [FiniteDimensional ℝ E] in
theorem swap_action (V : Rot E) (v : E ⊗[ℝ] E) :
    commIsometry ℝ E E (congrIsometry V V v) =
      congrIsometry V V (commIsometry ℝ E E v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y a b => rw [map_add,map_add,map_add,map_add,a,b]

theorem clip_sides (Q : Submodule ℝ E) (v : E ⊗[ℝ] E) :
    clip Q v = firstOp Q.starProjection
      (commIsometry ℝ E E (firstOp Q.starProjection (commIsometry ℝ E E v))) := by
  apply mat_injective
  rw [clip_apply,mat_vec]
  ext x
  rw [first_apply,mat_swap,first_adjoint,mat_swap,adjoint_adjoint]
  rfl

theorem clip_error (Q : Submodule ℝ E) (V : Rot E) (v : E ⊗[ℝ] E) :
    ‖clip Q (congrIsometry V V v)-congrIsometry V V (clip Q v)‖ ≤
      2*commError Q.starProjection V * ‖v‖ := by
  rw [clip_sides,clip_sides]
  refine (front_error _ Q.starProjection_norm_le _ _ _ _).trans ?_
  rw [← swap_action,← map_sub,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map,two_mul,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    ((first_contract _ _).trans_eq (LinearIsometryEquiv.norm_map _ _)) (commError_nonneg _ _))
  rw [swap_action,first_interchange]
  exact (first_norm _ _).trans_eq (by
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    rfl)


end Front
end BGT.Gap.Power.Rotations
