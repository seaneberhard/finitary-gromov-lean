/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramLedger

/-! Absorb a numerical coefficient in one power of the scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

set_option exponentiation.threshold 25000000
variable {t d j k l m a : ℕ}

theorem coeff (big : 6000001 ≤ t) {c : ℝ} (h : c ≤ 6000001)
    (w : l < m) : c*power t l ≤ power t m := by
  refine (mul_le_mul_of_nonneg_right (h.trans (power_big big 1 le_rfl)) (power_pos big _).le).trans ?_
  rw [power_mul]
  exact power_mono big (by omega)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
