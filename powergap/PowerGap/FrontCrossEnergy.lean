/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCrossRows

/-! Both crossed flattenings have norm at most the single-slot bound. -/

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


variable {A₀ B₀ C₀ D₀ : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype D₀]


variable {x : A₀ × C₀ → E ⊗[ℝ] E} {c : B₀ → A₀ → ℝ} {y : B₀ × C₀ → E ⊗[ℝ] E}
    {z : A₀ → E ⊗[ℝ] E} {b₀ : OrthonormalBasis D₀ ℝ E}


theorem TripleFlat.hit_total (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ l, ‖hit b₀ z v i l‖^2 ≤ a * ∑ i, ‖v i‖^2 := by
  have e (i l) : ‖hit b₀ z v i l‖^2 =
      ∑ j, ⟪b₀ i,adjoint (mat (z l)) (v j)⟫^2 := by
    rw [← b₀.sum_sq_inner_right (hit b₀ z v i l)]
    simp only [hit_eval,adjoint_inner_right]
  simp only [e]
  rw [sum_comm,mul_sum]
  conv_lhs =>
    arg 2; ext l; rw [sum_comm]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_right]
  exact sum_le_sum fun j _ => t.left (v j)

theorem TripleFlat.middle (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ k, (∑ j, ⟪doubleRow b₀ z i j k,v j⟫)^2 ≤ a^2 * ∑ j, ‖v j‖^2 := by
  simp only [double_middle,b₀.sum_sq_inner_left]
  refine (sum_le_sum fun i _ => t.row (hit b₀ z v i)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.hit_total b₀ v) t.pos

theorem TripleFlat.last (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ i, ∑ j, (∑ k, ⟪doubleRow b₀ z i j k,v k⟫)^2 ≤ a^2 * ∑ k, ‖v k‖^2 := by
  simp only [double_last,b₀.sum_sq_inner_left]
  refine (sum_le_sum fun i _ => t.column (hit b₀ z v i)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.hit_total b₀ v) t.pos

end Front
end BGT.Gap.Power.Rotations
