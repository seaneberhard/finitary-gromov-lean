/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSupportCut

/-! A singular-value bound on the complement of an approximate low-rank operator. -/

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


open Submodule
variable [FiniteDimensional ℝ E] {P Q C T S : Submodule ℝ E} {D : Finset (Rot E)}
  {r : ℕ} {v x y : E} {J K : E →L[ℝ] E}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M H Z O : E →L[ℝ] E} {ε g τ α : ℝ}


theorem left_gram (W : E →L[ℝ] E) (x : E) :
    ⟪(W*adjoint W) x,x⟫ = ‖adjoint W x‖^2 := by
  change ⟪W (adjoint W x),x⟫ = _
  rw [← adjoint_inner_right,real_inner_self_eq_norm_sq]

theorem restricted_zero (image : ∀ x, Z x ∈ Q) (hx : x ∈ Qᗮ) :
    adjoint Z x = 0 := by
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [adjoint_inner_left]
  exact (mem_orthogonal' _ _).mp hx _ (image _)

theorem gram_low (h : RankError W r δ) :
    ∃ Q : Submodule ℝ E, finrank ℝ Q ≤ r ∧ Below (W*adjoint W) Q (δ^2) := by
  obtain ⟨Q,Z,k,f,z⟩ := h
  refine ⟨Q,k,?_⟩
  intro x hx
  have m := ((adjoint (W-Z)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((adjoint.norm_map _).le.trans z) (norm_nonneg _))
  rw [map_sub,sub_apply,restricted_zero f hx,sub_zero] at m
  rw [left_gram,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) m 2

theorem gram_residual (p : 0 ≤ ε) (small : δ ≤ ε^2)
    (low : Below (W*adjoint W) Q δ) : ‖Qᗮ.starProjection*W‖ ≤ ε := by
  rw [← adjoint.norm_map,transpose_mul,proj_adj]
  apply opNorm_le_bound _ p
  intro x
  have h := (low _ (proj_mem Qᗮ x)).trans
    (mul_le_mul_of_nonneg_right small (sq_nonneg _))
  rw [left_gram,← mul_pow] at h
  exact (le_of_sq_le_sq h (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Qᗮ.norm_starProjection_apply_le x) p)


end Front
end BGT.Gap.Power.Rotations
