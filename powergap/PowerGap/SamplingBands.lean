/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleCost

/-! Adapt the order, sample size and refinement price to the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

set_option exponentiation.threshold 1500000
variable {t d : ℕ}

def powerLength (t d : ℕ) : ℕ :=
  2*min 61200 (max 1700 (2*(Nat.log t d-193599)/3))

def momentOrder (t d : ℕ) : ℕ := t^(powerLength t d + 20)
def spreadDegree (t d : ℕ) : ℕ := powerLength t d / 2 + 20
def listOrder (t d : ℕ) : ℕ := 194919 - powerLength t d

theorem powerLength_lo (t d : ℕ) : 2000 ≤ powerLength t d := by
  unfold powerLength
  omega

theorem powerLength_hi (t d : ℕ) : powerLength t d ≤ 122400 := by
  unfold powerLength
  omega

theorem upper_band (big : 600001 ≤ t) {e h : ℕ} (lo : t^e ≤ d) (cut : ¬ t^h ≤ d) : e < h :=
  lt_of_not_ge fun w => cut ((Nat.pow_le_pow_right (by omega) w).trans lo)

theorem projected_band (big : 600001 ≤ t) {e : ℕ} (top : e ≤ 300001) (lo : t^e ≤ d) :
    2*e+2-powerLength t d+1 ≤ e+192799 := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

theorem projected_level (big : 600001 ≤ t) {e i : ℕ} (top : e < 285900) (lo : t^e ≤ d)
    (fit : i+2 ≤ 35290) (rank : 194999+3*i ≤ max 198029 (e+900)) :
    2*e+2-powerLength t d+1 ≤ e+(194299-i) := by
  by_cases hi : i ≤ 1010
  · exact (projected_band big (by omega) lo).trans (Nat.add_le_add_left (by omega) _)
  have h : 194999+3*i ≤ e+900 := (le_max_iff.mp rank).resolve_left (by omega)
  clear rank
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

end Sketch
end BGT.Gap.Power.Rotations
