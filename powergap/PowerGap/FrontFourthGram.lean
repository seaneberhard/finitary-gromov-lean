/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFourthSum

/-! Quadratic estimates for both sums of marginal Gram matrices. -/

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


theorem lg_inner (W T : E →L[ℝ] E) :
    ⟪vec (lg W),vec T⟫ = ⟪vec W,vec (T*W)⟫ := by
  rw [vec_trace,lg_adjoint,vec_trace,lg,mul_assoc,realTr_comm W,mul_assoc]

theorem lg_bound (W T : E →L[ℝ] E) :
    ⟪vec (lg W),vec T⟫ ≤ ‖T‖*‖vec W‖^2 := by
  have b := first_norm (vec W) T
  rw [firstOp,mat_vec] at b
  rw [lg_inner]
  exact ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left b (norm_nonneg _))).trans_eq (by ring)

theorem rg_bound (W T : E →L[ℝ] E) :
    ⟪vec (rg W),vec T⟫ ≤ ‖T‖*‖vec W‖^2 := by
  have b := lg_bound (adjoint W) T
  rw [lg,adjoint_adjoint,vec_adjoint] at b
  exact b

theorem vec_total (s : Finset I) (w : I → (E →L[ℝ] E)) :
    vec (∑ i ∈ s, w i) = ∑ i ∈ s, vec (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_vec]
  | @insert i s h ih => rw [sum_insert h,vec_add,ih,sum_insert h]

theorem gram_sum (w : I → (E →L[ℝ] E)) (f : (E →L[ℝ] E) → E →L[ℝ] E)
    (b : ∀ X T, ⟪vec (f X),vec T⟫ ≤ ‖T‖*‖vec X‖^2)
    (cap : ‖∑ i ∈ s, f (w i)‖ ≤ α) :
    ‖vec (∑ i ∈ s, f (w i))‖^2 ≤ α*(∑ i ∈ s, ‖vec (w i)‖^2) := by
  rw [← real_inner_self_eq_norm_sq,mul_sum]
  conv => lhs; lhs; rw [vec_total]
  rw [sum_inner]
  exact sum_le_sum fun i _ => (b _ _).trans
    (mul_le_mul_of_nonneg_right cap (sq_nonneg _))


end Front
end BGT.Gap.Power.Rotations
