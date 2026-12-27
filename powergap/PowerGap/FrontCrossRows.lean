/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDoubleMass

/-! Coordinate formulas for the two crossed pairings of the four slots. -/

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


variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (v : D₀ → E)

def hit (i : D₀) (l : A₀) :=
  adjoint (mat (pack b₀ v)) (mat (z l) (b₀ i))

omit [Fintype A₀] in
theorem hit_eval (i j : D₀) (l : A₀) :
    ⟪b₀ j,hit b₀ z v i l⟫ = ⟪mat (z l) (b₀ i),v j⟫ := by
  rw [hit,adjoint_inner_right,pack_at,real_inner_comm]

theorem double_middle (i k : D₀) :
    ∑ j, ⟪doubleRow b₀ z i j k,v j⟫ =
    ⟪∑ l, mat (z l) (hit b₀ z v i l),b₀ k⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← b₀.sum_repr' (hit b₀ z v i l)]
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,hit_eval]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem double_last (i j : D₀) :
    ∑ k, ⟪doubleRow b₀ z i j k,v k⟫ =
    ⟪∑ l, adjoint (mat (z l)) (hit b₀ z v i l),b₀ j⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [adjoint_inner_left,real_inner_comm (mat (z l) (b₀ j)) (hit b₀ z v i l)]
  rw [← b₀.sum_inner_mul_inner (mat (z l) (b₀ j)) (hit b₀ z v i l)]
  simp only [hit_eval]

end Front
end BGT.Gap.Power.Rotations
