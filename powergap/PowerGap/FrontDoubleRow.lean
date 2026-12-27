/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSumOperator

/-! A four-slot tensor given by the covariance of the matrix slices. -/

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


def doubleRow (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (i j k : D₀) :=
  ∑ l, ⟪mat (z l) (b₀ j),b₀ k⟫ • mat (z l) (b₀ i)

variable (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E)

theorem double_pairing (i j k l : D₀) :
    ⟪doubleRow b₀ z i j k,b₀ l⟫ = ⟪doubleRow b₀ z j i l,b₀ k⟫ := by
  simp only [doubleRow,sum_inner,real_inner_smul_left]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem double_vector (i j k : D₀) :
    doubleRow b₀ z i j k = mat (mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j)) (b₀ i) := by
  simp only [doubleRow,raw_at,map_sum,map_smul,_root_.sum_apply,smul_apply,mat_inner]

theorem double_left (v : D₀ → E) (j k : D₀) :
    ∑ i, ⟪doubleRow b₀ z i j k,v i⟫ = ⟪mat (mat (raw z) (pack b₀ v)) (b₀ j),b₀ k⟫ := by
  simp only [double_vector,← pack_at b₀ v]
  rw [← pair_inner b₀]
  have h : ⟪mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j),pack b₀ v⟫ =
      ⟪b₀ k ⊗ₜ[ℝ] b₀ j,mat (raw z) (pack b₀ v)⟫ := raw_symm z _ _
  rw [h,mat_inner]
  exact real_inner_comm (mat (raw z) (pack b₀ v)) (b₀ k ⊗ₜ[ℝ] b₀ j)

end Front
end BGT.Gap.Power.Rotations
