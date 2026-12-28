/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRootLaw

/-! Choose enough local directions to exceed the given covering budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem pulse_ranks {w : ℕ} (big : 120000000 ≤ t) (dim : t^53999000 ≤ d)
    (rk : w ≤ t^53935000) :
    12*(w+20) < d ∧ 4*w+8+8*t^53500000 ≤ d ∧ 2*t^106800000 ≤ (t^53500000)^2 := by
  have tp : 0 < t := by omega
  have e := Nat.pow_le_pow_right tp (by decide : (53500000:ℕ) ≤ 53935000)
  have a : 1000*t^53935000 ≤ d :=
    (Nat.mul_le_mul_right _ (by omega : 1000 ≤ t)).trans
      ((pow_succ' t 53935000).symm.le.trans ((Nat.pow_le_pow_right tp (by decide)).trans dim))
  have g : 0 < t^53935000 := by positivity
  refine ⟨by omega,by omega,?_⟩
  rw [← pow_mul]
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans
    ((pow_succ' t 106800000).symm.le.trans (Nat.pow_le_pow_right tp (by decide)))

theorem root_coeff (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    32 ≤ power t 400000000 ∧
    (d:ℝ)*(52*((d:ℝ)^2+1)^4+2) < (power t 400000000)^2 ∧
    16*(d:ℝ)^2 < (power t 400000000)^5 := by
  have h : 6000001 ≤ t := by omega
  have a : (d:ℝ) ≤ power t 58260000 := Nat.cast_le.mpr dim
  have z := power_pos h 58260000
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
  rw [power_pow] at b
  have e : (d:ℝ)^2+1 ≤ power t 117000000 := by
    linarith only [b,power_one h (58260000*2),power_gain h (by decide : 58260000*2 < (117000000:ℕ))
      (by norm_num : (2:ℝ) ≤ 6000001)]
  have f := pow_le_pow_left₀ (by positivity) e 4
  rw [power_pow] at f
  have g : 52*((d:ℝ)^2+1)^4+2 ≤ power t 470000000 := by
    linarith only [f,power_one h (117000000*4),power_gain h
      (by decide : 117000000*4 < (470000000:ℕ)) (by norm_num : (54:ℝ) ≤ 6000001)]
  have w := mul_le_mul a g (by positivity) z.le
  rw [power_mul] at w
  rw [power_pow,power_pow]
  refine ⟨?_,?_,?_⟩
  · linarith only [power_one h 1,power_gain h (by decide : 1 < (400000000:ℕ))
      (by norm_num : (32:ℝ) ≤ 6000001)]
  · linarith only [w,power_pos h (58260000+470000000),power_gain h
      (by decide : 58260000+470000000 < (400000000:ℕ)*2) (by norm_num : (2:ℝ) ≤ 6000001)]
  · linarith only [b,power_pos h (58260000*2),power_gain h
      (by decide : 58260000*2 < (400000000:ℕ)*5) (by norm_num : (17:ℝ) ≤ 6000001)]

end Front
end BGT.Gap.Power.Rotations
