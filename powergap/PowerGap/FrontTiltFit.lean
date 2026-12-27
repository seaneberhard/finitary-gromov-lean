/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontClockCap

/-! Normalize by one plus the rank so the zero-dimensional defect is allowed. -/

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


variable {D T₀ : Finset (Rot E)} {law : Law E} {θ ω : ℝ}


variable {d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem tilt_fit (big : 120000000 ≤ t) (high : t^53999000 < d)
    (small : r*t^2 ≤ d) :
    ((r:ℝ)+1)*(3/(d:ℝ))*t ≤ 1 := by
  have tp : 0 < t := by omega
  have dp : 0 < d := by omega
  have u := (Nat.pow_le_pow_right tp (by decide : 2 ≤ (53999000:ℕ))).trans high.le
  have v : 6*t ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have a := Nat.mul_le_mul_left r v
  have w : (r+1)*3*t ≤ d := by
    have z : (r+1)*3*t + (r+1)*3*t = r*(6*t)+6*t := by ring
    omega
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast w

theorem normalize_fix (h : Fixed D id (law.mean (tilted P)) δ) :
    Fixed D id (normalizedTilt law P ((finrank ℝ P:ℝ)+1)) δ := by
  intro U hu
  rw [normalizedTilt,commError_smul,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (commError_nonneg _ _)
    (inv_le_one_of_one_le₀ (by simp))).trans (h _ hu)


end Front
end BGT.Gap.Power.Rotations
