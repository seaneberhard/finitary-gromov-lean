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

set_option exponentiation.threshold 25000000
variable {t d : ℕ}

def powerLength (t d : ℕ) : ℕ :=
  2*min 383015 (max 1700 ((Nat.log t d-1509599)/2))

def momentOrder (t d : ℕ) : ℕ := t^(powerLength t d + 20)
def spreadDegree (t d : ℕ) : ℕ := powerLength t d / 2 + 20
def listOrder (t d : ℕ) : ℕ := 1512319 - powerLength t d

theorem powerLength_lo (t d : ℕ) : 2000 ≤ powerLength t d := by
  unfold powerLength
  omega

theorem powerLength_hi (t d : ℕ) : powerLength t d ≤ 766030 := by
  unfold powerLength
  omega

theorem upper_band (big : 6000001 ≤ t) {e h : ℕ} (lo : t^e ≤ d) (cut : ¬ t^h ≤ d) : e < h :=
  lt_of_not_ge fun w => cut ((Nat.pow_le_pow_right (by omega) w).trans lo)

theorem projected_band (big : 6000001 ≤ t) {e : ℕ} (top : e < 2276000) (lo : t^e ≤ d) :
    2*e+2-powerLength t d+1 ≤ e+1510199 := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

theorem projected_level (big : 6000001 ≤ t) {e i : ℕ} (top : e < 2234500) (lo : t^e ≤ d)
    (_fit : i+2 ≤ 311557) (rank : 2*i ≤ min 510016 (max 2016 (min e 3000001-2234500+16))) :
    2*e+2-powerLength t d+1 ≤ e+(1511699-i) := by
  have hi : i ≤ 1010 := by omega
  exact (projected_band big (by omega) lo).trans (Nat.add_le_add_left (by omega) _)

end Sketch
end BGT.Gap.Power.Rotations
