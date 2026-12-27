/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLongScale

/-! A single field word budget allowing both constrained words and long averaging products. -/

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


variable {a : ℝ}

def reachField (η a : ℝ) : ℕ := ⌊(η*a^2)⁻¹⌋₊

theorem reach_lower (d : 0 < η) (ap : 0 < a) (le : a ≤ (p:ℝ))
    (big : 1 ≤ (p:ℝ)) (low : η ≤ ((p:ℝ)^24)⁻¹) : p^4 ≤ reachField η a := by
  apply Nat.le_floor
  rw [Nat.cast_pow,← one_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (p:ℝ)^4*(((p:ℝ)^24)⁻¹*(p:ℝ)^2) := by gcongr
    _ = (p:ℝ)^6/((p:ℝ)^24) := by rw [div_eq_mul_inv]; ring
    _ ≤ 1 := (div_le_one (pow_pos (ap.trans_le le) _)).mpr
      (pow_le_pow_right₀ big (by decide))

theorem reach_cost (d : 0 < η) (ap : 0 < a) (le : (q:ℝ) ≤ a) :
    ((q*reachField η a:ℕ):ℝ)*η*a ≤ 1 := by
  have pos : 0 < η*a^2 := by positivity
  have u := Nat.floor_le (inv_pos.mpr pos).le
  rw [Nat.cast_mul]
  calc
    _ ≤ a*(η*a^2)⁻¹*η*a := by unfold reachField; gcongr
    _ = (η*a^2)⁻¹ * (η*a^2) := by ring
    _ = 1 := inv_mul_cancel₀ pos.ne'


end Front
end BGT.Gap.Power.Rotations
