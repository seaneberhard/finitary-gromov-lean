/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontRootWindow

/-! The existing moment law at the new base is a consequence of the tested range. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem RootWindow.upper (a : RootWindow t u) (tp : 0 < t)
    (fit : 120*k ≤ 4*m) : u^k ≤ t^m := by
  apply (Nat.pow_le_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm k,mul_comm m,pow_mul]
  exact (Nat.pow_le_pow_left a.high k).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right tp fit)

theorem RootWindow.lower (a : RootWindow t u)
    (fit : 100*m ≤ 2999*k) : t^m ≤ u^k := by
  have h := a.big
  have tp := Nat.pos_of_ne_zero (show t ≠ 0 by
    intro z
    have o := a.high
    rw [z,zero_pow (by decide)] at o
    exact (by positivity : 0 < u^4).not_ge o)
  apply (Nat.pow_le_pow_iff_left (by decide : (100:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm k,mul_comm m,pow_mul u]
  exact (Nat.pow_le_pow_right tp fit).trans (by
    rw [pow_mul t]
    exact Nat.pow_le_pow_left a.low _)

theorem RootWindow.order (a : RootWindow t u) (tp : 0 < t) (dp : 0 < d) (dim : d ≤ t^58260000) :
    momentOrder u d ≤ t^13350000 := by
  have p := a.big
  have b : d < u^1943000 := by
    apply lt_of_le_of_lt (dim.trans (a.lower (by decide : 100*58260000 ≤ 2999*(1942999:ℕ))))
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  have h : Nat.log u d < 1943000 :=
    (Nat.log_lt_iff_lt_pow (by omega) dp.ne').mpr b
  unfold momentOrder powerLength
  apply a.upper tp
  omega

end Front
end BGT.Gap.Power.Rotations
