/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleCost

/-! Simultaneously choose the moment order and sample length from four ranges of dimensions. -/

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
  if t^275100 ≤ d then 91980 else if t^266000 ≤ d then 87450 else
  if t^255000 ≤ d then 80000 else 70200

def momentOrder (t d : ℕ) : ℕ := t^(powerLength t d + 20)
def spreadDegree (t d : ℕ) : ℕ := powerLength t d / 2 + 20
def listOrder (t d : ℕ) : ℕ := 231520 - powerLength t d
def sampleGain (t d : ℕ) : ℕ := 231499 - 2*powerLength t d
def edgeOrder (t d : ℕ) : ℕ := 160960 - powerLength t d
def fineOrder (t d : ℕ) : ℕ := 91993 + (edgeOrder t d + 1)

theorem powerLength_lo (t d : ℕ) : 70200 ≤ powerLength t d := by
  unfold powerLength
  split_ifs <;> decide

theorem powerLength_hi (t d : ℕ) : powerLength t d ≤ 91980 := by
  unfold powerLength
  split_ifs <;> decide

theorem upper_band (big : 600001 ≤ t) {e h : ℕ} (lo : t^e ≤ d) (cut : ¬ t^h ≤ d) : e < h :=
  lt_of_not_ge fun w => cut ((Nat.pow_le_pow_right (by omega) w).trans lo)

theorem projected_band (big : 600001 ≤ t) {e : ℕ} (top : e ≤ 300000) (lo : t^e ≤ d) :
    2*e+2-powerLength t d+1 ≤ e+208024 := by
  unfold powerLength
  split_ifs with u v w
  · omega
  · have := upper_band big lo u
    omega
  · have := upper_band big lo v
    omega
  · have := upper_band big lo w
    omega

theorem fine_band (big : 600001 ≤ t) {e i : ℕ} (fit : i+2 ≤ 23000)
    (lo : t^e ≤ d) (bound : 231580+(i+i) ≤ e+1) :
    fineOrder t d < 231200-(i+i+i) := by
  unfold fineOrder edgeOrder powerLength
  split_ifs with u v w
  · omega
  · have := upper_band big lo u
    omega
  · have := upper_band big lo v
    omega
  · have := upper_band big lo w
    omega

theorem fine_end (t d : ℕ) : fineOrder t d < 230000 := by
  unfold fineOrder edgeOrder
  have := powerLength_lo t d
  omega

end Sketch
end BGT.Gap.Power.Rotations
