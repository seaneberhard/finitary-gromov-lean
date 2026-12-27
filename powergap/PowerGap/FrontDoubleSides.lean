/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontCrossEnergy

/-! Each marginal of the squared two-slot covariance is bounded by the square of the slot bound. -/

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


theorem TripleFlat.first_sq (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : E) :
    ∑ i, ‖mat (raw z) (u ⊗ₜ[ℝ] b₀ i)‖^2 ≤ a^2*‖u‖^2 := by
  refine (sum_le_sum fun i _ => raw_square z (u ⊗ₜ[ℝ] b₀ i) (t.joint.op t.pos)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t.pos
  have h (l i) : ⟪z l,u ⊗ₜ[ℝ] b₀ i⟫ = ⟪b₀ i,adjoint (mat (z l)) u⟫ := by
    rw [adjoint_inner_right,mat_inner]
  simp only [raw_energy,h]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_right]
  exact t.left u

theorem TripleFlat.next_sq (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E)
    (u : E) :
    ∑ i, ‖mat (raw z) (b₀ i ⊗ₜ[ℝ] u)‖^2 ≤ a^2*‖u‖^2 := by
  refine (sum_le_sum fun i _ => raw_square z (b₀ i ⊗ₜ[ℝ] u) (t.joint.op t.pos)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t.pos
  have h (l i) : ⟪z l,b₀ i ⊗ₜ[ℝ] u⟫ = ⟪mat (z l) u,b₀ i⟫ := (mat_inner _ _ _).symm
  simp only [raw_energy,h]
  rw [sum_comm]
  simp only [b₀.sum_sq_inner_left]
  exact t.right u

theorem double_flip (b₀ : OrthonormalBasis D₀ ℝ E) (z : A₀ → E ⊗[ℝ] E) (i j k : D₀) (u : E) :
    ⟪doubleRow b₀ z i j k,u⟫ = ⟪mat (mat (raw z) (u ⊗ₜ[ℝ] b₀ i)) (b₀ j),b₀ k⟫ := by
  rw [double_vector,mat_inner]
  conv_rhs => rw [mat_inner]
  have h : ⟪mat (raw z) (b₀ k ⊗ₜ[ℝ] b₀ j),u ⊗ₜ[ℝ] b₀ i⟫ =
      ⟪b₀ k ⊗ₜ[ℝ] b₀ j,mat (raw z) (u ⊗ₜ[ℝ] b₀ i)⟫ := raw_symm z _ _
  rw [h]
  exact real_inner_comm (mat (raw z) (u ⊗ₜ[ℝ] b₀ i)) (b₀ k ⊗ₜ[ℝ] b₀ j)

theorem TripleFlat.output (t : TripleFlat z a) (b₀ : OrthonormalBasis D₀ ℝ E) (u : E) :
    ∑ i, ∑ j, ∑ k, ⟪doubleRow b₀ z i j k,u⟫^2 ≤ a^2*‖u‖^2 := by
  simp only [double_flip,b₀.sum_sq_inner_left,← pair_norm b₀]
  exact t.first_sq b₀ u

end Front
end BGT.Gap.Power.Rotations
