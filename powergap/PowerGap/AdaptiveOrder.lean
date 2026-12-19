/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleCost

/-! The order of the highest moment depends on the dimension of the selected subspace. -/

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

def powerLength (t d : ℕ) : ℕ := if t^258000 ≤ d then 87450 else 74000
def momentOrder (t d : ℕ) : ℕ := t^(powerLength t d + 20)
def spreadDegree (t d : ℕ) : ℕ := powerLength t d / 2 + 20
def sampleGain (t d : ℕ) : ℕ := 147279 - powerLength t d

theorem powerLength_lo (t d : ℕ) : 74000 ≤ powerLength t d := by
  unfold powerLength
  split <;> decide

theorem powerLength_hi (t d : ℕ) : powerLength t d ≤ 87450 := by
  unfold powerLength
  split <;> decide

theorem moment_order_le (big : 600001 ≤ t) (d : ℕ) :
    momentOrder t d ≤ t^87470 :=
  Nat.pow_le_pow_right (by omega) (by have := powerLength_hi t d; omega)

theorem moment_order_base (big : 600001 ≤ t) (d : ℕ) :
    t^60000 ≤ momentOrder t d :=
  Nat.pow_le_pow_right (by omega) (by have := powerLength_lo t d; omega)

theorem spread_degree_sq (t d : ℕ) :
    (power t (spreadDegree t d))^2 = power t (powerLength t d+40) := by
  rw [sq,power_mul]
  unfold spreadDegree powerLength
  split <;> rfl

theorem spread_cost (big : 600001 ≤ t) (rank : t^235198 ≤ d) :
    4000*power t (powerLength t d+40)*power t 153000 ≤ (d:ℝ) := by
  rw [mul_assoc,power_mul]
  unfold powerLength
  split
  · rename_i high
    exact (power_gain big (by decide : 87450+40+153000 < 258000) (by norm_num)).trans
      (Nat.cast_le.mpr high)
  exact (power_gain big (by decide : 74000+40+153000 < 235198) (by norm_num)).trans
    (Nat.cast_le.mpr rank)

theorem sample_headroom (t d : ℕ) :
    powerLength t d+20+sampleGain t d < 147300 ∧ 50000 ≤ sampleGain t d := by
  unfold sampleGain
  have := powerLength_hi t d
  omega

theorem sample_gain (big : 600001 ≤ t) (rank : t^235198 ≤ d) :
    (power t 153000)^2 ≤ (d:ℝ) * power t (sampleGain t d-600) := by
  unfold sampleGain powerLength
  rw [sq,power_mul]
  split
  · rename_i high
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr high : power t 258000 ≤ (d:ℝ))
      (power_pos big _).le)
    change power t (153000+153000) ≤ power t 258000 * power t (147279-87450-600)
    rw [power_mul]
    exact power_mono big (by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rank : power t 235198 ≤ (d:ℝ))
    (power_pos big _).le)
  change power t (153000+153000) ≤ power t 235198 * power t (147279-74000-600)
  rw [power_mul]
  exact power_mono big (by decide)

theorem wide_fee (big : 600001 ≤ t) {j : ℕ} (ord : j ≤ momentOrder t d) :
    j*t^147300 ≤ t^235140 := by
  refine (Nat.mul_le_mul_right _ (ord.trans (moment_order_le big d))).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end Sketch
end BGT.Gap.Power.Rotations
