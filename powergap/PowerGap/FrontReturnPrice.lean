/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontReturnPowers

/-! Range of the scalar approximation after taking powers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem return_price (big : 120000000 ≤ t) (l : n ≤ heightN t 22000000) :
    2*((n:ℝ)*(tower t 22600000)⁻¹)+((t:ℝ)^50000)⁻¹*4 ≤ (invPower t 24000)^2 := by
  have h : 6000001 ≤ t := by omega
  have q : (n:ℝ) ≤ tower t 22000000 := by rw [← height_cast]; exact_mod_cast l
  have a := (inv_fee big (by decide : 22000000 < 22600000) q).trans
    (inv_step big (by decide : 20000 ≤ 22000000))
  have e := (energy_noise big).1.trans (invPower_mono h (by decide : 50000 ≤ 100000000))
  have f := invPower_gain h (by decide : 24000+24000 < 50000)
    (by norm_num : (6:ℝ) ≤ 6000001)
  have w : ((t:ℝ)^50000)⁻¹ = invPower t 50000 := by rw [invPower,power,Nat.cast_pow]
  rw [w,sq,invPower_mul]
  linarith only [e,a,f,invPower_pos h 50000]

end Front
end BGT.Gap.Power.Rotations
