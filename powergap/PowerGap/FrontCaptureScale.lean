/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontFieldWords

/-! Cost of a single common exceptional space, independent of the number of later tests. -/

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


variable {a b : ℝ}

theorem capture_scale (large : 80000 ≤ a) (pos : 0 ≤ b) (dim : b ≤ a) (ep : 0 ≤ η) :
    b^2 * (((a^10)⁻¹)⁻¹ * (a^4*η)) ≤ a^16*η ∧
    b^2 * (((a^10)⁻¹)⁻¹ * (4*(a^16*η))) ≤ a^30*η ∧
    a^4*(b*(a^10)⁻¹) ≤ (a⁻¹)^2/4 ∧
    b < a^4*((a⁻¹)^2/4) ∧ 0+b*(a^10)⁻¹ ≤ (a⁻¹)^2 := by
  have ap : 0 < a := by linarith
  have one : 1 ≤ a := by linarith
  rw [inv_inv]
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ a^2*(a^10*(a^4*η)) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ a^2*(a^10*(a^2*(a^16*η))) := by
        have w : 4 ≤ a^2 := (show (4:ℝ) ≤ a by linarith).trans (le_self_pow₀ one (by decide))
        gcongr
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right dim
      (inv_nonneg.mpr (pow_nonneg ap.le _))) (by positivity)).trans ?_
    have w : 4 ≤ a^3 := (show (4:ℝ) ≤ a by linarith).trans (le_self_pow₀ one (by decide))
    field_simp
    linarith
  · refine lt_of_le_of_lt dim ?_
    field_simp
    linarith
  · rw [zero_add]
    refine (mul_le_mul_of_nonneg_right dim (inv_nonneg.mpr (pow_nonneg ap.le _))).trans ?_
    field_simp
    exact one_le_pow₀ one


end Front
end BGT.Gap.Power.Rotations
