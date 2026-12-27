/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLowOrders

/-! Transport of covariance, harmonicity and row support from a tensor to its marginal. -/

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


variable {Ω : Type} [Fintype Ω] {y : Ω → E ⊗[ℝ] E} {J K : E →L[ℝ] E}

theorem raw_transport [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (x : Ω → E) :
    mat (raw (A ∘ x)) = (A.comp (mat (raw x))).comp (adjoint A) := by
  ext z
  change mat (raw (A ∘ x)) z = A (mat (raw x) (adjoint A z))
  simp only [raw_at,Function.comp_apply,map_sum,map_smul,adjoint_inner_right]

theorem raw_clip (Q : Submodule ℝ E) (y : Ω → E ⊗[ℝ] E) :
    raw (clip Q ∘ y) = vec (clip Q * mat (raw y) * clip Q) := by
  conv_lhs => rw [← vec_mat (raw _)]
  rw [raw_transport,clip_adjoint]
  rfl

theorem raw_harmonic (h : ∀ i, PairHarmonic J K (y i)) (z : E ⊗[ℝ] E) :
    PairHarmonic J K (mat (raw y) z) := by
  intro a b c d
  rw [raw_at,inner_sum]
  exact sum_eq_zero fun i _ => by rw [real_inner_smul_right,h i a b c d,mul_zero]

theorem raw_rows (h : ∀ i, Pᗮ.starProjection * mat (y i) = mat (y i)) (z : E ⊗[ℝ] E) :
    Pᗮ.starProjection * mat (mat (raw y) z) = mat (mat (raw y) z) := by
  simp only [raw_at,map_sum,map_smul,mul_sum,mul_smul_comm,h]

end Front
end BGT.Gap.Power.Rotations
