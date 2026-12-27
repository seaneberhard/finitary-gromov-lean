/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPeakControl

/-! Parameters for the marginal cut and the compression error. -/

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


variable {d a m : ℝ}

theorem peak_half (big : 5 ≤ n) :
    1 ≤ (↑(n/2:ℕ):ℝ)*(5/(2*(n:ℝ))) := by
  have e : 0 < n := by omega
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (by omega : 2*n ≤ (n/2)*5)

theorem peak_budget (big : 80000 ≤ a) (pos : 0 < d) (dim : d ≤ a)
    (price : a^12 ≤ m) (ep : 0 ≤ η) :
    d^2*(((a^4)⁻¹)⁻¹*(a^4*η)) ≤ m*η ∧
    5/(2*d)+d*(a^4)⁻¹+(3*(m⁻¹+m⁻¹))^2 ≤ 3/d := by
  have ap : 0 < a := by linarith
  have one : 1 ≤ a := by linarith
  have am := (le_self_pow₀ one (by decide : (12:ℕ) ≠ 0)).trans price
  have mp := ap.trans_le am
  have inv : m⁻¹ ≤ a⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le ap am
  constructor
  · rw [inv_inv]
    calc
      _ ≤ a^2*(a^4*(a^4*η)) := by gcongr
      _ = a^10*η := by ring
      _ ≤ m*η := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ one (by decide : 10 ≤ (12:ℕ))).trans price) ep
  have b : d*(a^4)⁻¹+(3*(m⁻¹+m⁻¹))^2 ≤ 1/(2*d) := by
    calc
      _ ≤ a*(a^4)⁻¹+(3*(a⁻¹+a⁻¹))^2 := by gcongr
      _ ≤ 1/(2*a) := by
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right big ap.le,big]
      _ ≤ 1/(2*d) := by gcongr
  rw [add_assoc]
  refine (add_le_add le_rfl b).trans_eq ?_
  field_simp
  ring


end Front
end BGT.Gap.Power.Rotations
