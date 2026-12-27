/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSampleSpace

/-! Only the error after compressing the output slot is charged to the sample. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L R : E →ₗᵢ[ℝ] F}
  {X Y Z : Rot E} {U V : Rot F} {δ η ρ σ : ℝ} {p n H c k q j l : ℕ}
  {s : Finset I} {A : I → Rot F} {B : I → Rot E}


open Submodule
variable [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {t w r : ℕ}
  {J K : E →L[ℝ] E} {s' : Finset I} {D : Finset (Rot E)}


variable {P C T : Submodule ℝ E} {N i b m : ℕ} {u v : Finset I} {θ : ℕ → ℝ}


open ContinuousLinearMap InnerProductSpace TensorProduct
variable {W M Z : E →L[ℝ] E}


variable {R : Finset (Rot E)} {ε : ℝ}


variable {Z : Rot E} {Ω D₀ M₀ : Type} [Fintype Ω] [Fintype D₀] [Fintype M₀]
  {x : (Ω → D₀) → E} {b₀ : OrthonormalBasis D₀ ℝ E} {u₀ : Ω → Table M₀ D₀}


variable [DecidableEq Ω]

omit [DecidableEq (Rot E)] in
theorem sample_error (P : Submodule ℝ E) (u₀ : Ω → Table M₀ D₀)
    (x : (Ω → D₀) → E) (dp : 0 < (finrank ℝ E:ℝ)) (tp : 6000001 ≤ t)
    (small : ‖sampled u₀ (Pᗮ.starProjection ∘ x) - raw (Pᗮ.starProjection ∘ x)‖^2 ≤
      ((finrank ℝ E:ℝ)*power t 516)⁻¹) :
    ∃ O : E →L[ℝ] E, O.toLinearMap.IsSymmetric ∧
      ‖vec O‖^2 * power t 516 ≤ (finrank ℝ E:ℝ) ∧
      O = (finrank ℝ E:ℝ) • (Pᗮ.starProjection*(mat (raw x)-mat (sampled u₀ x))*Pᗮ.starProjection) := by
  let y := Pᗮ.starProjection ∘ x
  refine ⟨(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y),?_,?_,?_⟩
  · intro z w
    have a : ⟪mat (raw y) z,w⟫ = ⟪z,mat (raw y) w⟫ := raw_symm _ z w
    have b : ⟪mat (sampled u₀ y) z,w⟫ = ⟪z,mat (sampled u₀ y) w⟫ := sample_symm _ _ z w
    change ⟪(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y) z,w⟫ =
      ⟪z,(finrank ℝ E:ℝ) • mat (raw y - sampled u₀ y) w⟫
    rw [real_inner_smul_left,real_inner_smul_right,map_sub,sub_apply,sub_apply,
      inner_sub_left,inner_sub_right,a,b]
  · rw [vec_smul,vec_mat,norm_smul,Real.norm_of_nonneg dp.le,norm_sub_rev,mul_pow]
    have h := power_pos tp 516
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small (sq_nonneg _)) h.le).trans ?_
    exact le_of_eq (by field_simp)
  dsimp only [y]
  rw [← neg_sub, map_neg,projected_sample,map_sub,← neg_sub (mat (sampled u₀ x))
    (mat (raw x)),mul_neg,neg_mul]

end Front
end BGT.Gap.Power.Rotations
