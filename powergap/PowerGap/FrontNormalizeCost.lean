/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalizeTest

/-! The gain in the normalized motion still fits within the tolerance of the second sign test. -/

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


theorem normal_motion {d : ℕ} (big : 120000000 ≤ t) (dim : (d:ℝ) ≤ testScale t)
    (p : 0 ≤ ε) (m : a^2 ≤ (d:ℝ)*power t 18400000) :
    a*(testScale t^30*ε) ≤ testScale t^60*ε := by
  have b : 6000001 ≤ t := by omega
  have f : 80000 ≤ testScale t := tower_big b _ (by decide)
  have ap : 1 ≤ testScale t := by linarith
  have l := (pair_room big).2
  have vp := (pair_room big).1
  have x : power t 18400000 ≤ testScale t :=
    (power_mono b (by decide : 18400000 ≤ (58260000:ℕ))).trans
      (l.1.trans ((le_self_pow₀ (by linarith : 1 ≤ pairScale t)
        (by decide : (11:ℕ) ≠ 0)).trans l.2))
  have w : a ≤ testScale t := le_of_sq_le_sq (m.trans
    ((mul_le_mul dim x (power_pos b _).le (by linarith)).trans_eq (sq _).symm)) (by linarith)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ p
  exact (mul_le_mul_of_nonneg_right w (by positivity)).trans
    ((pow_succ' _ _).symm.le.trans (pow_le_pow_right₀ ap (by decide)))

theorem enough_mass {d : ℕ} (big : 120000000 ≤ t)
    (p : invPower t 4600000 < a) (e : a^4 ≤ (d:ℝ)*b) :
    1 ≤ (d:ℝ)*power t 18400000*b := by
  have h : 6000001 ≤ t := by omega
  have u := (pow_le_pow_left₀ (invPower_pos h _).le p.le 4).trans e
  rw [invPower_pow,invPower,← one_div,div_le_iff₀ (power_pos h _)] at u
  rw [mul_right_comm]
  exact u

end Front
end BGT.Gap.Power.Rotations
