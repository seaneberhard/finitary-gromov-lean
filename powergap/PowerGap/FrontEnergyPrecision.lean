/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyRange

/-! The additive precision and the price of discarded fibres. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem energy_precision (big : 120000000 ≤ t) :
    (tower t 4)⁻¹ ≤ invPower t 100000000 := by
  have dim : t ≤ t^58260000 := Nat.le_self_pow (by decide) _
  have q : power t 100000000 ≤ tower t 4 := by
    simpa only [power,one_mul,Nat.cast_pow] using dim_fee big dim (by decide : 3 < 4)
      (by norm_num : (1:ℝ) ≤ 80000) (by omega : 100000000+1 ≤ t)
  exact inv_anti₀ (power_pos (by omega) _) q

theorem energy_pay (big : 120000000 ≤ t) (k : ℕ)
    (le : invPower t 100000000 ≤ ε) :
    10*((2^(2*k) : ℕ):ℝ)/((2^(2*k+t^4) : ℕ):ℝ) ≤ 10*ε := by
  rw [pow_add,Nat.cast_mul,div_mul_eq_div_div,mul_div_cancel_right₀ _
    (by positivity : ((2^(2*k) : ℕ):ℝ) ≠ 0),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (energy_precision big).trans le

theorem energy_noise (big : 120000000 ≤ t) :
    32*(tower t 20000)⁻¹ ≤ invPower t 100000000 ∧
    2*gridTheta t ≤ invPower t 100000000 := by
  have p := tower_big (by omega : 6000001 ≤ t) 4 (by decide)
  exact ⟨(inv_fee big (by decide : 4 < 20000) (by linarith only [p])).trans (energy_precision big),
    (inv_fee big (by decide : 4 < 22675000) (by linarith only [p])).trans (energy_precision big)⟩

end Front
end BGT.Gap.Power.Rotations
