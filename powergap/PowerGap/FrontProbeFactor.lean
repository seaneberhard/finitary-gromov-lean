/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontProbeImage

/-! Recover the letter difference on the rotated image of a sample. -/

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


omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem probe_resolution (big : 120000000 ≤ t) :
    (tower (t^20) 4)⁻¹*tower (t^20) 3 ≤ ((t:ℝ)^2)⁻¹ := by
  have h := probe_large big
  have tp : 0 < t := by omega
  have l : (t:ℝ)^2 ≤ tower (t^20) 3 := by
    rw [← Nat.cast_pow]
    apply strong_dim h _ _ (by decide)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right tp (by decide)
  rw [mul_comm,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left l (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise h (by decide) (by omega)))

variable {Z : Rot E}

omit [DecidableEq (Rot E)] in
theorem probe_factor (big : 120000000 ≤ t)
    (pre : ∀ x ∈ Pᗮ, ∃ y, W y = x ∧ ‖y‖ ≤ tower (t^20) 3 * ‖x‖)
    (near : ‖(op (X*Z)-op (Y*Z))*W‖ ≤ (tower (t^20) 4)⁻¹) :
    ‖(op X-op Y)-(op X-op Y)*tilted P Z‖ ≤ ((t:ℝ)^2)⁻¹ := by
  have h := image_record pre near (inv_nonneg.mpr (tower_pos _ _).le)
    (probe_resolution big) (by positivity)
  rw [← op_right Z,sub_mul,mul_assoc _ (tilted P Z),tilted,mul_assoc _ (op Z⁻¹),← map_mul,
    inv_mul_cancel,map_one,mul_one,← mul_assoc]
  rw [map_mul,map_mul,← sub_mul,show Pᗮ.starProjection = 1-P.starProjection from
    P.starProjection_orthogonal,mul_sub,mul_one] at h
  exact h

end Front
end BGT.Gap.Power.Rotations
