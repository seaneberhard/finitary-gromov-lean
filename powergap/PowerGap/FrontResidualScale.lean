/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontResidualCut

/-! Choosing the gap and allowance for the range cut. -/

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


variable {a d : ℝ}

theorem residual_scale (big : 80000 ≤ a) (dp : 0 ≤ d) (dim : d ≤ a)
    (pos : 0 ≤ δ) (b : δ ≤ (a^12)⁻¹) (ep : 0 ≤ η) :
    √d * δ ≤ 1 ∧ δ^2 + d*(a^8)⁻¹ ≤ ((a^3)⁻¹)^2 ∧
    d^2 * (((a^8)⁻¹)⁻¹ * (14*(8*(a*η)))) ≤ a^12*η := by
  have one : 1 ≤ a := by linarith
  have ap : 0 < a := by linarith
  refine ⟨?_,?_,?_⟩
  · have s : √d ≤ a := Real.sqrt_le_iff.mpr
      ⟨ap.le,dim.trans (le_self_pow₀ one (by decide))⟩
    exact (mul_le_mul (s.trans (le_self_pow₀ one (by decide : 12 ≠ (0:ℕ)))) b pos
      (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  · refine (add_le_add (pow_le_pow_left₀ pos b 2)
      (mul_le_mul_of_nonneg_right dim (by positivity))).trans ?_
    field_simp
    have z := mul_le_mul_of_nonneg_left (by linarith : 2 ≤ a)
      (by positivity : 0 ≤ a^17)
    linarith only [z,one_le_pow₀ (n:=17) one]
  · rw [inv_inv]
    calc
      _ ≤ a^2*(a^8*(14*(8*(a*η)))) := by gcongr
      _ = 112*(a^11*η) := by ring
      _ ≤ a*(a^11*η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring


end Front
end BGT.Gap.Power.Rotations
