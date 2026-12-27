/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSampleFit

/-! On the intersection of three large subspaces the sample has a quantitative lower bound. -/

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


variable {x : E}

omit [FiniteDimensional ℝ E] in
theorem lower_displacement {d : ℝ} (p : 0 < d)
    (lo : 1/(32*d)*‖x‖^2 ≤ ⟪W x,x⟫)
    (err : ⟪O x,x⟫ = d*(⟪W x,x⟫-⟪M x,x⟫))
    (h : ‖O x‖ ≤ 1/100000*‖x‖) :
    ‖x‖ ≤ 64*d*‖M x‖ := by
  by_cases nz : x = 0
  · simp [nz]
  have f := (real_inner_le_norm (O x) x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have g := mul_le_mul_of_nonneg_left (real_inner_le_norm (M x) x) p.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at lo
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr nz)
  linarith only [lo,f,g,err,sq_nonneg ‖x‖]

theorem sample_lower {d : ℝ} (p : 0 < d)
    (lo : 1/(32*d)*‖x‖^2 ≤ ⟪W x,x⟫)
    (hx : x ∈ Q) (hc : x ∈ Cᗮ)
    (h : ‖O*Cᗮ.starProjection‖ ≤ 1/100000)
    (e : O = d • (Q.starProjection*(W-M)*Q.starProjection)) :
    ‖x‖ ≤ 64*d*‖M x‖ := by
  have l := ((O*Cᗮ.starProjection).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [mul_apply_eq_comp,starProjection_eq_self_iff.mpr hc] at l
  refine lower_displacement p lo ?_ l
  rw [e,smul_apply,mul_apply_eq_comp,mul_apply_eq_comp,starProjection_eq_self_iff.mpr hx,
    real_inner_smul_left,inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hx,
    sub_apply,inner_sub_left]

end Front
end BGT.Gap.Power.Rotations
