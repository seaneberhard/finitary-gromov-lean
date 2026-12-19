/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SamplingBands

/-! The selected orders pay for both the number of tests and their variance. -/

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

theorem moment_order_le (big : 600001 ≤ t) (d : ℕ) :
    momentOrder t d ≤ t^108960 :=
  Nat.pow_le_pow_right (by omega) (by have := powerLength_hi t d; omega)

theorem moment_order_base (big : 600001 ≤ t) (d : ℕ) :
    t^15000 ≤ momentOrder t d :=
  Nat.pow_le_pow_right (by omega) (by have := powerLength_lo t d; omega)

theorem spread_degree_sq (t d : ℕ) :
    (power t (spreadDegree t d))^2 = power t (powerLength t d+40) := by
  rw [sq,power_mul]
  unfold spreadDegree powerLength
  congr 1
  omega

theorem spread_cost (big : 600001 ≤ t) (rank : t^218898 ≤ d) :
    4000*power t (powerLength t d+40)*power t 190650 ≤ (d:ℝ) := by
  rw [mul_assoc,power_mul]
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 218898).trans_le rank
  exact (power_gain big (by unfold powerLength; omega : powerLength t d+40+190650 < Nat.log t d)
    (by norm_num)).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))

theorem sample_headroom (t d : ℕ) :
    powerLength t d+20+sampleGain t d < listOrder t d ∧ 900 ≤ sampleGain t d := by
  unfold sampleGain listOrder
  have := powerLength_hi t d
  omega

theorem sample_gain (big : 600001 ≤ t) (rank : t^218898 ≤ d) :
    (power t (190650-spreadDegree t d))^2 ≤ (d:ℝ)*power t (sampleGain t d-600) := by
  have h := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have v : 0 < d := (pow_pos (by omega : 0 < t) 218898).trans_le rank
  have l : power t (Nat.log t d) ≤ (d:ℝ) := Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne')
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (power_pos big _).le)
  rw [sq,power_mul,power_mul]
  apply power_mono big
  unfold sampleGain spreadDegree powerLength
  omega

theorem wide_fee (big : 600001 ≤ t) {j : ℕ} (ord : j ≤ momentOrder t d) :
    j*t^(listOrder t d) ≤ t^218840 := by
  refine (Nat.mul_le_mul_right _ ord).trans ?_
  unfold momentOrder listOrder
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by have := powerLength_hi t d; omega)

end Sketch
end BGT.Gap.Power.Rotations
