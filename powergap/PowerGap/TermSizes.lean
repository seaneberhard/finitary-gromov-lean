/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermBit
public import PowerGap.TermFees

/-! The energy and payment inequalities in the high dimensional range. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


structure TerminalSize (u d e a : ℕ) : Prop where
  big : 6000001 ≤ u
  high : 2362900 ≤ e
  stop : e ≤ 3000001
  floor : u^e ≤ d
  ceil : d ≤ u^(e+1)
  dim : d ≤ u^3000001
  pulse : 2*a+815400+2 ≤ 2*e
  cost : 2*a+2 ≤ e+1547900

theorem TerminalSize.prices (p : TerminalSize u d e a) (h : n ≤ 160*u^a) :
    u*u^3000001 ≤ d*u^1547900 ∧ d*u^807240 ≤ d*u^1547900 ∧
    n^2 ≤ d*u^1547900 ∧ n < d := by
  have b := p.big
  have up : 0 < u := by omega
  have f := p.high
  have c := p.cost
  have g := p.pulse
  have l := Nat.mul_le_mul_right (u^1547900) p.floor
  rw [← pow_add] at l
  have m := h.trans (Summand.step b (show a < a+1 by omega) (by decide))
  refine ⟨?_,Nat.mul_le_mul_left _ (Nat.pow_le_pow_right up (by decide)),?_,?_⟩
  · rw [← pow_succ']
    exact (Nat.pow_le_pow_right up (by omega)).trans l
  · refine (Nat.pow_le_pow_left m _).trans ?_
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right up (by omega)).trans l
  exact m.trans_lt ((Nat.pow_lt_pow_right (by omega : 1 < u) (by omega : a+1 < e)).trans_le p.floor)

theorem TerminalSize.room (p : TerminalSize u d e a) (h : n ≤ d) :
    (n:ℝ)*invPower u 6000000 ≤ invPower u 2600000 := by
  have g := p.big
  have m : (n:ℝ) ≤ power u 3000001 := Nat.cast_le.mpr (h.trans p.dim)
  rw [invPower,invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos g _) (power_pos g _),one_mul]
  refine (mul_le_mul_of_nonneg_right m (power_pos g _).le).trans ?_
  rw [power_mul]
  exact power_mono g (by decide)

end Sketch
end BGT.Gap.Power.Rotations
