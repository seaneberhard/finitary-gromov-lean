/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPowerEnd

/-! A fixed number of steps suffices to take the bias below one per cent. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem deficit_limit : 1 < (201/200:ℝ)^20000*(1/10^28) := by
  have a : (2:ℝ) ≤ (201/200:ℝ)^200 := by norm_num
  have k := pow_le_pow_left₀ (by norm_num) a 100
  rw [← pow_mul] at k
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2^100*(1/10^28))
    (mul_le_mul_of_nonneg_right k (by norm_num))

theorem deficit_step (lo : 1/100 < a) (hi : 1/10^28 ≤ 1-a) (step : b ≤ a^2+1/10^40) :
    (201/200)*(1-a) ≤ 1-b := by
  have p := mul_nonneg (sub_nonneg.mpr lo.le) (le_trans (by norm_num) hi)
  linarith only [p,hi,step]

theorem deficit_base (i : ℕ) : (1:ℝ)/10^28 ≤ (201/200)^i*(1/10^28) :=
  le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))

end Front
end BGT.Gap.Power.Rotations
