/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLowResidual

/-! A projection bound on insertions controls the insertion defect after a cut of a harmonic tensor. -/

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


variable [FiniteDimensional ℝ F] {R₀ : Rot E} {S₀ : Rot F}
    {T₀ Y₀ : E ⊗[ℝ] F} {L₀ : Submodule ℝ (E ⊗[ℝ] F)}


theorem slot_defect (h : ∀ X ∈ L₀, ‖firstOp P.starProjection X‖ ≤ (1/64)*‖X‖)
    (harm : T₀ ∈ L₀ᗮ) (en : ‖T₀‖ ≤ 1) :
    ‖L₀.starProjection (firstOp Pᗮ.starProjection T₀)‖ ≤ 1/64 := by
  let X := firstOp Pᗮ.starProjection T₀
  let H := L₀.starProjection X
  have m : H ∈ L₀ := proj_mem _ _
  have e : ⟪X,H⟫ = ‖H‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have w := L₀.starProjection_inner_eq_zero X H m
    rw [inner_sub_left] at w
    exact sub_eq_zero.mp w
  have z : ⟪T₀,H⟫ = 0 := (mem_orthogonal' _ _).mp harm H m
  have f : ‖H‖^2 = ⟪T₀,-firstOp P.starProjection H⟫ := by
    rw [← e,show X = firstOp Pᗮ.starProjection T₀ from rfl,first_orth,inner_sub_left,z,first_move,inner_neg_right,zero_sub]
  have l := (real_inner_le_norm T₀ (-firstOp P.starProjection H)).trans
    (mul_le_of_le_one_left (norm_nonneg _) en)
  rw [norm_neg,← f] at l
  change ‖H‖ ≤ 1/64
  rcases (norm_nonneg H).eq_or_lt with q|q
  · rw [← q];norm_num
  exact le_of_mul_le_mul_right (by rw [← sq];exact l.trans (h H m)) q


end Front
end BGT.Gap.Power.Rotations
