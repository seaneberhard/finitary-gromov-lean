/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontQuietTrace

/-! Absorbing the polynomial column error and exponentially small corner error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem quiet_budget (big : 120000000 ≤ t) (dim : d ≤ t^58260000)
    (p : tower t 22830000 ≤ a) (lo : (tower t 22724000)⁻¹ ≤ b) :
    100*(d:ℝ)^2*invPower t 200000000 ≤ 1 ∧
    100*(d:ℝ)^2*(a^6)⁻¹ ≤ b := by
  have h : 6000001 ≤ t := by omega
  have y : (d:ℝ) ≤ power t 58260000 := Nat.cast_le.mpr dim
  have g := dim_ceiling big dim
  have o : 100 ≤ tower t 3 := le_trans (by norm_num) (tower_big h _ (by decide))
  have q : 100*(d:ℝ)^2 ≤ tower t 22724000 :=
    (mul_le_mul o (pow_le_pow_left₀ (by positivity) g 2) (by positivity) (tower_pos _ _).le).trans
      ((pow_succ' _ 2).symm.le.trans (tower_raise h (by decide) (by omega)))
  have u : tower t 22726000 ≤ a^6 :=
    ((tower_mono h (by decide)).trans p).trans (le_self_pow₀ ((tower_one _ _).trans p) (by decide))
  have l := noise_floor big q u 1 (by decide)
  rw [pow_one] at l
  refine ⟨?_,l.trans lo⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) y 2) (by norm_num)) (invPower_pos h _).le).trans ?_
  rw [power_pow]
  exact (power_inv_gain (k:=1) h (by decide) (by norm_num)).trans (invPower_one h _)

theorem quiet_absorb {d : ℝ} (dp : 1 ≤ d) (v : 0 ≤ a) (hp : 0 < b)
    (u : 100*d^2*a ≤ 1) (w : 100*d^2*δ ≤ b) :
    d*(d*(8*(2*a*b)+2*δ)+2*a*b) < b := by
  have p := mul_le_mul_of_nonneg_right u hp.le
  have q := mul_le_mul_of_nonneg_right (le_self_pow₀ dp (by decide : 2 ≠ 0))
    (mul_nonneg v hp.le)
  linarith only [p,q,w,hp]

end Front
end BGT.Gap.Power.Rotations
