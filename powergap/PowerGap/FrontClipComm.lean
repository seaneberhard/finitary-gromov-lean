/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontClipAction

/-! A one-slot screen costs twice the original commutator in operator norm on matrix space. -/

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


theorem clip_comm (Q : Submodule ℝ E) (V : Rot E) :
    commError (clip Qᗮ) (congrIsometry V V) ≤ 2*commError Q.starProjection V := by
  have e : commError Qᗮ.starProjection V = commError Q.starProjection V := by
    rw [commError,commError,show Qᗮ.starProjection = 1-Q.starProjection from
      Q.starProjection_orthogonal,sub_mul,one_mul,mul_sub,mul_one]
    rw [show (op V-Q.starProjection*op V)-(op V-op V*Q.starProjection) =
      -(Q.starProjection*op V-op V*Q.starProjection) by abel,norm_neg]
  refine opNorm_le_bound _ (mul_nonneg (by norm_num) (commError_nonneg _ _)) ?_
  intro x
  rw [← e]
  exact clip_error Qᗮ V x

theorem first_packed [FiniteDimensional ℝ F] {Y : Type} [Fintype Y]
    (c : OrthonormalBasis Y ℝ F) (A : E →L[ℝ] E) (x : Y → E) :
    pack c (A ∘ x) = firstOp A (pack c x) := by
  apply mat_injective
  ext y
  rw [first_apply,← c.sum_repr' y]
  simp only [map_sum,map_smul,pack_at,Function.comp_apply]


end Front
end BGT.Gap.Power.Rotations
