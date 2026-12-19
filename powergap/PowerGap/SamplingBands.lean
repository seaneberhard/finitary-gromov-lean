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

set_option exponentiation.threshold 1200000
variable {t d : ℕ}

def powerLength (t d : ℕ) : ℕ :=
  2*min 59550 (max 1000 (2*(Nat.log t d-208700)/3))

def momentOrder (t d : ℕ) : ℕ := t^(powerLength t d + 20)
def spreadDegree (t d : ℕ) : ℕ := powerLength t d / 2 + 20
def listOrder (t d : ℕ) : ℕ := 211420 - powerLength t d
def edgeOrder (t d : ℕ) : ℕ := 208410 - powerLength t d
def fineOrder (t d : ℕ) : ℕ := min 164000 ((416800-Nat.log t d)+56)

theorem powerLength_lo (t d : ℕ) : 2000 ≤ powerLength t d := by
  unfold powerLength
  omega

theorem powerLength_hi (t d : ℕ) : powerLength t d ≤ 119100 := by
  unfold powerLength
  omega

theorem upper_band (big : 600001 ≤ t) {e h : ℕ} (lo : t^e ≤ d) (cut : ¬ t^h ≤ d) : e < h :=
  lt_of_not_ge fun w => cut ((Nat.pow_le_pow_right (by omega) w).trans lo)

theorem projected_band (big : 600001 ≤ t) {e : ℕ} (top : e ≤ 300000) (lo : t^e ≤ d) :
    2*e+2-powerLength t d+1 ≤ e+209300 := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

theorem projected_level (big : 600001 ≤ t) {e i : ℕ} (top : e ≤ 300000) (lo : t^e ≤ d)
    (fit : i+2 ≤ 29810) (rank : 211500+3*i ≤ e+3300) :
    2*e+2-powerLength t d+1 ≤ e+(210800-i) := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

theorem fine_band (big : 600001 ≤ t) {e i : ℕ} (fit : i+2 ≤ 29890)
    (lo : t^e ≤ d) (bound : 211500+3*i ≤ e+3300) :
    fineOrder t d < 211000-(i+i+i) := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold fineOrder
  omega

theorem fine_end (t d : ℕ) : fineOrder t d < 209500 := by
  unfold fineOrder
  omega

end Sketch
end BGT.Gap.Power.Rotations
