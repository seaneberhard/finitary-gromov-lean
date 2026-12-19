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
  2*min 54470 (max 13500 ((Nat.log t d-190900)/2))

def momentOrder (t d : ℕ) : ℕ := t^(powerLength t d + 20)
def spreadDegree (t d : ℕ) : ℕ := powerLength t d / 2 + 20
def listOrder (t d : ℕ) : ℕ := 218820 - powerLength t d
def sampleGain (t d : ℕ) : ℕ := 218799 - 2*powerLength t d
def edgeOrder (t d : ℕ) : ℕ := 190660 - powerLength t d
def fineOrder (t d : ℕ) : ℕ := min 164000 ((381300-Nat.log t d)+56)

theorem powerLength_lo (t d : ℕ) : 27000 ≤ powerLength t d := by
  unfold powerLength
  omega

theorem powerLength_hi (t d : ℕ) : powerLength t d ≤ 108940 := by
  unfold powerLength
  omega

theorem upper_band (big : 600001 ≤ t) {e h : ℕ} (lo : t^e ≤ d) (cut : ¬ t^h ≤ d) : e < h :=
  lt_of_not_ge fun w => cut ((Nat.pow_le_pow_right (by omega) w).trans lo)

theorem projected_band (big : 600001 ≤ t) {e : ℕ} (top : e ≤ 300000) (lo : t^e ≤ d) :
    2*e+2-powerLength t d+1 ≤ e+191064 := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

theorem fine_band (big : 600001 ≤ t) {e i : ℕ} (fit : i+2 ≤ 27300)
    (lo : t^e ≤ d) (bound : 218880+(i+i) ≤ e+1) :
    fineOrder t d < 218400-(i+i+i) := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold fineOrder
  omega

theorem fine_end (t d : ℕ) : fineOrder t d < 216900 := by
  unfold fineOrder
  omega

end Sketch
end BGT.Gap.Power.Rotations
