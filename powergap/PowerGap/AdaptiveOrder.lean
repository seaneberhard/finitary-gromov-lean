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
    momentOrder t d ≤ t^92000 :=
  Nat.pow_le_pow_right (by omega) (by have := powerLength_hi t d; omega)

theorem moment_order_base (big : 600001 ≤ t) (d : ℕ) :
    t^60000 ≤ momentOrder t d :=
  Nat.pow_le_pow_right (by omega) (by have := powerLength_lo t d; omega)

theorem spread_degree_sq (t d : ℕ) :
    (power t (spreadDegree t d))^2 = power t (powerLength t d+40) := by
  rw [sq,power_mul]
  unfold spreadDegree powerLength
  split_ifs <;> rfl

theorem spread_cost (big : 600001 ≤ t) (rank : t^231598 ≤ d) :
    4000*power t (powerLength t d+40)*power t 160950 ≤ (d:ℝ) := by
  rw [mul_assoc,power_mul]
  have go {l e : ℕ} (h : t^e ≤ d) (room : l+40+160950 < e) :
      4000*power t (l+40+160950) ≤ (d:ℝ) :=
    (power_gain big room (by norm_num)).trans (Nat.cast_le.mpr h)
  unfold powerLength
  split_ifs with u v w
  · exact go u (by decide)
  · exact go v (by decide)
  · exact go w (by decide)
  · exact go rank (by decide)

theorem sample_headroom (t d : ℕ) :
    powerLength t d+20+sampleGain t d < listOrder t d ∧ 46000 ≤ sampleGain t d := by
  unfold sampleGain listOrder
  have := powerLength_hi t d
  omega

theorem sample_gain (big : 600001 ≤ t) (rank : t^231598 ≤ d) :
    (power t 160950)^2 ≤ (d:ℝ)*power t (sampleGain t d-600) := by
  have go {e g : ℕ} (h : t^e ≤ d) (room : 160950+160950 ≤ e+g) :
      (power t 160950)^2 ≤ (d:ℝ)*power t g := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : power t e ≤ (d:ℝ))
      (power_pos big _).le)
    change (power t 160950)^2 ≤ power t e * power t g
    rw [sq,power_mul,power_mul]
    exact power_mono big room
  unfold sampleGain powerLength
  split_ifs with u v w
  · exact go u (by decide)
  · exact go v (by decide)
  · exact go w (by decide)
  · exact go rank (by decide)

theorem wide_fee (big : 600001 ≤ t) {j : ℕ} (ord : j ≤ momentOrder t d) :
    j*t^(listOrder t d) ≤ t^231540 := by
  refine (Nat.mul_le_mul_right _ ord).trans ?_
  unfold momentOrder listOrder
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by have := powerLength_hi t d; omega)

end Sketch
end BGT.Gap.Power.Rotations
