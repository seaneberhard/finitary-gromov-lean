/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTraceSeed

/-! The length, bit cost and number of doubling steps used for each scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


structure Rate (b h z : ℕ) : Prop where
  room : (h+42)*8000 ≤ z*7999
  length : z+1 ≤ 20000000
  fit : z+b+1 ≤ 27187900

theorem rate_long : Rate 9480004 17600000 17650000 := by
  constructor <;> decide

theorem rate_middle : Rate 20020004 7050000 7100000 := by
  constructor <;> decide

theorem odds_high (big : 6000001 ≤ t)
    (fit : n+1000 ≤ w)
    (gain : ((15999/8000)^rounds t w*invPower t n)*(1-a) ≤ a)
    (gap : invPower t 1000 < 1-a) (hi : a ≤ 1) : False := by
  have e : power t (n+1000) < (15999/8000:ℝ)^rounds t w :=
    (power_mono big fit).trans_lt (rounds_growth _ _)
  have v := mul_lt_mul e gap.le (invPower_pos big 1000) ((power_pos big (n+1000)).le.trans e.le)
  have k := mul_lt_mul_of_pos_right v (invPower_pos big n)
  have u : power t (n+1000)*invPower t 1000*invPower t n=1 := by
    rw [mul_assoc,mul_comm (invPower t 1000),invPower_mul,invPower,
      mul_inv_cancel₀ (power_pos big _).ne']
  linarith only [k,hi,gain,u]

theorem odds_lower (big : 6000001 ≤ t) {x : ℝ} {w ℓ s : ℕ}
    (fit : s ≤ w+(ℓ+2))
    (gain : ((15999/8000)^rounds t w*invPower t s)*(1-x) ≤ x) :
    invPower t (ℓ+3) ≤ x := by
  have r : invPower t (ℓ+2) ≤ (15999/8000)^rounds t w*invPower t s := by
    refine le_trans ?_ (mul_le_mul (rounds_growth t w).le (invPower_mono big fit)
      (invPower_pos big _).le (by positivity))
    rw [invPower,invPower,← power_mul t w (ℓ+2),mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]
  by_contra! z
  have k : x < 1/2 := z.trans_le ((invPower_tiny big (by omega)).trans (by norm_num))
  have a := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-x by linarith only [k])
    (invPower_pos big (ℓ+2)).le
  have b := (mul_le_mul_of_nonneg_right r (show 0 ≤ 1-x by linarith only [k])).trans gain
  linarith only [a,b,z,invPower_gain big (by omega : ℓ+2 < ℓ+3) (by norm_num : (2:ℝ) ≤ 6000001)]


end Front
end BGT.Gap.Power.Rotations
