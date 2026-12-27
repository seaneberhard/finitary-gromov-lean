/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFourthGram

/-! Projecting onto the approximating image turns rank control into a pointwise fourth moment inequality. -/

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


theorem proj_sq (P : Submodule ℝ E) : P.starProjection * P.starProjection = P.starProjection := by
  ext x
  exact starProjection_eq_self_iff.mpr (proj_mem P x)

theorem proj_hs (P : Submodule ℝ E) : ‖vec P.starProjection‖ ≤ √(finrank ℝ P:ℝ) := by
  have a := rows_bound P P.starProjection
  rw [proj_sq] at a
  exact a.trans (mul_le_of_le_one_right (by positivity) P.starProjection_norm_le)

theorem gproject (P : Submodule ℝ E) (W : E →L[ℝ] E) :
    ⟪vec (lg W),vec P.starProjection⟫ = ‖vec (P.starProjection*W)‖^2 := by
  rw [lg_inner,vec_trace,vec_square,transpose_mul,proj_adj,mul_assoc,
    ← mul_assoc P.starProjection,proj_sq]

theorem proj_decomp (P : Submodule ℝ E) (W : E →L[ℝ] E) :
    ‖vec W‖^2 = ‖vec (P.starProjection*W)‖^2 + ‖vec (Pᗮ.starProjection*W)‖^2 := by
  rw [← gproject,← gproject,lg_inner,lg_inner,
    show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
    sub_mul,one_mul,vec_sub,inner_sub_right,real_inner_self_eq_norm_sq]
  ring

theorem ApproxRank.quadratic (h : ApproxRank W r δ) :
    ‖vec W‖^2 ≤ √(r:ℝ)*‖vec (lg W)‖ + δ^2 := by
  obtain ⟨P,Z,rank,mem,n⟩ := h
  have e : Pᗮ.starProjection*Z = 0 := by
    ext x
    exact proj_zero (mem _)
  have m := left_hs Pᗮ (W-Z)
  rw [mul_sub,e,sub_zero] at m
  rw [proj_decomp P W,← gproject,mul_comm]
  exact add_le_add ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((proj_hs P).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr rank))) (norm_nonneg _)))
    (pow_le_pow_left₀ (norm_nonneg _) (m.trans n) _)


end Front
end BGT.Gap.Power.Rotations
