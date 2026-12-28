/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingTally

/-! Final error of the small marked rotations. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
theorem Scale.last (s : Scale t x) :
    ((period t:ℝ)^8)⁻¹+((period t:ℝ)^8)⁻¹ ≤ invPower (t^73407600) 300 := by
  have z := s.real_p
  have r : 0 < (period t:ℝ) := by linarith
  have p := s.pos
  have le : (period t:ℝ)⁻¹ ≤ invPower (t^73407600) 300 := by
    unfold invPower power
    apply (inv_le_inv₀ r (by positivity)).mpr
    exact_mod_cast s.p_big
  have a : ((period t:ℝ)^4)⁻¹ ≤ (period t:ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) r).mpr (le_self_pow₀ (by linarith) (by decide))
  have h : 0 < ((period t:ℝ)^8)⁻¹ := by positivity
  linarith only [h,slack_margin z,a,le]

theorem Scale.rescale (s : Scale t x) :
    invPower (t^73407600) 300 ≤ invPower (t^73407600) 5 :=
  invPower_mono ((by have := s.big; omega : 6000001 ≤ t).trans
    (Nat.le_self_pow (by decide) _)) (by decide)

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
