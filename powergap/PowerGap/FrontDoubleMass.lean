/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDoubleRow

/-! The mass and the first two-by-two flattening of the order-four tensor. -/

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


theorem double_mass (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) :
    ∑ i, ∑ j, ∑ k, ‖doubleRow b₀ z i j k‖^2 = ‖raw z‖^2 := by
  rw [sum_comm,pair_norm (b₀.tensorProduct b₀),Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [OrthonormalBasis.tensorProduct_apply',pair_norm b₀]
  simp only [double_vector]

theorem TripleFlat.direct (t : TripleFlat z a)
    (b₀ : OrthonormalBasis D₀ ℝ E) (v : D₀ → E) :
    ∑ j, ∑ k, (∑ i, ⟪doubleRow b₀ z i j k,v i⟫)^2 ≤ a^2 * ∑ i, ‖v i‖^2 := by
  simp only [double_left,b₀.sum_sq_inner_left]
  rw [← pair_norm b₀,← pack_norm b₀,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((mat (raw z)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (t.joint.op t.pos) (norm_nonneg _))) 2

end Front
end BGT.Gap.Power.Rotations
