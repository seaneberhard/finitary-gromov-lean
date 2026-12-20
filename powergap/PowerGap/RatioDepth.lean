/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RatioPolynomial

/-! An explicit depth and conjugating radius. The depth estimate uses geometric decay of rotation angles and leaves a polynomial factor of room in the word lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Ratio
open Finset Filter Real
open scoped Pointwise

variable {R m k e L j r : ℕ} {H α : ℝ}
set_option exponentiation.threshold 25000000

namespace Parameters
variable (h : Parameters R m k e L j H)
include h

theorem scale : L ≤ L^200 := by
  exact (pow_one L).symm.le.trans (Nat.pow_le_pow_right h.lp (by decide))
theorem times : 1000000*e ≤ L :=
  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans h.poly

theorem tower : TowerRoom (L^200) L L (e*10) := by
  have b := h.big
  have q := h.scale
  have p := h.lp
  have many := h.times
  refine ⟨by omega,?_,?_,?_⟩
  · have u : 8^(e*10) = L^30 := by
      rw [h.radix,← pow_mul]
      change (2^3)^(e*10) = _
      rw [← pow_mul,show 3*(e*10) = e*30 by omega]
    rw [pow_succ,u]
    calc
      _ = 24*L^31 := by ring
      _ ≤ L*L^31 := Nat.mul_le_mul_right _ (by omega)
      _ = L^32 := (pow_succ' _ _).symm
      _ ≤ L^200 := Nat.pow_le_pow_right p (by decide)
  · refine (Nat.mul_le_mul_right _ (by omega : e*10+2 ≤ L)).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right p (by decide)
  have u : 2^e ≤ 2^(e*10) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← h.radix] at u
  rw [h.radix,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Parameters

end BGT.Gap.Power.Ratio
