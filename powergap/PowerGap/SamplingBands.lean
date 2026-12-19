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
  2*min 56950 (max 8000 (min (5*(Nat.log t d-199300)/8) ((Nat.log t d-184500)/2)))

def momentOrder (t d : ℕ) : ℕ := t^(powerLength t d + 20)
def spreadDegree (t d : ℕ) : ℕ := powerLength t d / 2 + 20
def listOrder (t d : ℕ) : ℕ := 215320 - powerLength t d
def edgeOrder (t d : ℕ) : ℕ := 199110 - powerLength t d
def fineOrder (t d : ℕ) : ℕ := min 164000 ((398200-Nat.log t d)+56)

theorem powerLength_lo (t d : ℕ) : 16000 ≤ powerLength t d := by
  unfold powerLength
  omega

theorem powerLength_hi (t d : ℕ) : powerLength t d ≤ 113900 := by
  unfold powerLength
  omega

theorem upper_band (big : 600001 ≤ t) {e h : ℕ} (lo : t^e ≤ d) (cut : ¬ t^h ≤ d) : e < h :=
  lt_of_not_ge fun w => cut ((Nat.pow_le_pow_right (by omega) w).trans lo)

theorem projected_band (big : 600001 ≤ t) {e : ℕ} (top : e ≤ 300000) (lo : t^e ≤ d) :
    2*e+2-powerLength t d+1 ≤ e+201000 := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold powerLength
  omega

theorem projected_level (big : 600001 ≤ t) {e i : ℕ} (top : e ≤ 300000) (lo : t^e ≤ d)
    (fit : i+2 ≤ 28420) (rank : 215380+(i+i) ≤ e+1) :
    2*e+2-powerLength t d+1 ≤ e+(214700-i) := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  have h₁ : e+i+3 ≤ 214700+2*56950 := by omega
  have h₂ : e+i+3 ≤ 214700+2*(5*(Nat.log t d-199300)/8) := by omega
  have h₃ : e+i+3 ≤ 214700+2*((Nat.log t d-184500)/2) := by omega
  have h₄ : e+i+3 ≤ 214700+powerLength t d := by
    unfold powerLength
    rw [← Nat.mul_min_mul_left, ← Nat.add_min_add_left]
    apply le_min h₁
    apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (le_max_right _ _)) _)
    rw [← Nat.mul_min_mul_left, ← Nat.add_min_add_left]
    exact le_min h₂ h₃
  omega

theorem fine_band (big : 600001 ≤ t) {e i : ℕ} (fit : i+2 ≤ 28500)
    (lo : t^e ≤ d) (bound : 215380+(i+i) ≤ e+1) :
    fineOrder t d < 214900-(i+i+i) := by
  have := Nat.le_log_of_pow_le (by omega : 1 < t) lo
  unfold fineOrder
  omega

theorem fine_end (t d : ℕ) : fineOrder t d < 213400 := by
  unfold fineOrder
  omega

end Sketch
end BGT.Gap.Power.Rotations
