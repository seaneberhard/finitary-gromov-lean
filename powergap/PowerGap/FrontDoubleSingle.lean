/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSynthesis

/-! All three input directions obey the same covariance bound as the output direction. -/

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


variable (b₀ : OrthonormalBasis D₀ ℝ E) (g : D₀ → ℝ)

theorem TripleFlat.first_vector (t : TripleFlat z a) :
    ∑ j, ∑ k, ‖∑ i, g i • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ i, g i^2 := by
  have h (j k l : D₀) :
      ⟪∑ i, g i • doubleRow b₀ z i j k,b₀ l⟫ =
      ⟪mat (mat (raw z) (b₀ l ⊗ₜ[ℝ] lin b₀ g)) (b₀ j),b₀ k⟫ := by
    rw [← double_second_vector]
    simp only [sum_inner,real_inner_smul_left]
    exact sum_congr rfl fun i _ => congrArg (fun w => g i*w) (double_pairing b₀ z i j k l)
  have m (j k) :
      ‖∑ i, g i • doubleRow b₀ z i j k‖^2 =
      ∑ l, ⟪mat (mat (raw z) (b₀ l ⊗ₜ[ℝ] lin b₀ g)) (b₀ j),b₀ k⟫^2 := by
    rw [← b₀.sum_sq_inner_left (∑ i, g i • doubleRow b₀ z i j k)]
    simp only [h]
  simp only [m]
  conv_lhs =>
    arg 2; ext j; rw [sum_comm]
  rw [sum_comm,← lin_norm b₀ g]
  simp only [b₀.sum_sq_inner_left,← pair_norm b₀]
  exact t.next_sq b₀ _

theorem TripleFlat.middle_vector (t : TripleFlat z a) :
    ∑ i, ∑ k, ‖∑ j, g j • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ j, g j^2 := by
  rw [sum_comm,← lin_norm b₀ g]
  simp only [double_second_vector,← pair_norm b₀]
  exact t.next_sq b₀ _

theorem TripleFlat.last_vector (t : TripleFlat z a) :
    ∑ i, ∑ j, ‖∑ k, g k • doubleRow b₀ z i j k‖^2 ≤ a^2*∑ k, g k^2 := by
  rw [sum_comm,← lin_norm b₀ g]
  simp only [double_third_vector,← pair_norm b₀]
  exact t.first_sq b₀ _

end Front
end BGT.Gap.Power.Rotations
