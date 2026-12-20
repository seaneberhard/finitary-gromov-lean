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
  2*min 66330 (max 1700 (2*(Nat.log t d-199900)/3))

def momentOrder (t d : ℕ) : ℕ := t^(powerLength t d + 20)
def spreadDegree (t d : ℕ) : ℕ := powerLength t d / 2 + 20
def listOrder (t d : ℕ) : ℕ := 201220 - powerLength t d

theorem powerLength_lo (t d : ℕ) : 2000 ≤ powerLength t d := by
  unfold powerLength
  omega

theorem powerLength_hi (t d : ℕ) : powerLength t d ≤ 132660 := by
  unfold powerLength
  omega

theorem upper_band (big : 600001 ≤ t) {e h : ℕ} (lo : t^e ≤ d) (cut : ¬ t^h ≤ d) : e < h :=
  lt_of_not_ge fun w => cut ((Nat.pow_le_pow_right (by omega) w).trans lo)

theorem projected_band (big : 600001 ≤ t) {e : ℕ} (top : e ≤ 300000) (lo : t^e ≤ d) :
    2*e+2-powerLength t d+1 ≤ e+199100 := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

theorem projected_level (big : 600001 ≤ t) {e i : ℕ} (top : e ≤ 300000) (lo : t^e ≤ d)
    (fit : i+2 ≤ 33210) (rank : 201300+3*i ≤ max 204330 (e+900)) :
    2*e+2-powerLength t d+1 ≤ e+(200600-i) := by
  by_cases hi : i ≤ 1010
  · exact (projected_band big top lo).trans (Nat.add_le_add_left (by omega) _)
  have h : 201300+3*i ≤ e+900 := (le_max_iff.mp rank).resolve_left (by omega)
  clear rank
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

end Sketch
end BGT.Gap.Power.Rotations
