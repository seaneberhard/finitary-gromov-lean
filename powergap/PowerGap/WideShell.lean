/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ShellCost

/-! A shorter product controls the first amplification even when the mixing tolerance is larger than the squared separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Sampling

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U X Y Z : Rot E} {B M : E →L[ℝ] E} {law : Law E} {r : ℝ}
variable {I : Type} {s : Finset I} {R : I → Rot E} {q n m : ℕ}
  [DecidableEq (Rot E)] {D c : Finset (Rot E)} {ρ ε : ℝ}
variable {S : Finset I} {δ : ℝ} {N j : ℕ}
variable {t : ℕ} {big : 6000001 ≤ t}
set_option exponentiation.threshold 25000000
variable [Finite I] {i h k : ℕ} {Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {a b : Finset (Rot E)}

theorem million_shift {a b : ℕ} (big : 6000001 ≤ t) (l : a+2 ≤ b) :
    1000000*invPower t b ≤ invPower t a := by
  have u := invPower_gain big (show a+1 < b by omega) (by norm_num : (1000:ℝ) ≤ 6000001)
  have v := invPower_gain big (show a < a+1 by omega) (by norm_num : (1000:ℝ) ≤ 6000001)
  linarith only [u,v]

theorem scale_move (big : 6000001 ≤ t) (a b : ℕ) :
    power t a * invPower t (a+b) = invPower t b := by
  rw [invPower,← power_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (power_pos big _).ne',one_mul]

omit [DecidableEq (Rot E)] in
theorem wide_shell {x h y : ℕ} (big : 6000001 ≤ t) (small : 200 ≤ x)
    (large : x ≤ 450000) (heq : h = (x+x)/3) (yeq : y = h+20)
    (low : invPower t x ≤ ρ) (high : ρ < invPower t y)
    (mix : Mixes law (invPower t (y+y))) (q : ℕ) :
    Feasible law q (t^371000*(4*q+1)) ρ (invPower t y) := by
  have tp : 0 < t := by omega
  have u := pow_le_pow_left₀ (invPower_pos big _).le low 2
  have v := pow_le_pow_left₀ ((invPower_pos big _).le.trans low) high.le 2
  rw [sq (invPower _ _),invPower_mul] at u v
  have mv (z : ℕ) (p : h ≤ z) : (↑(t^h:ℕ):ℝ)*invPower t z = invPower t (z-h) := by
    have a := scale_move big h (z-h)
    rwa [Nat.add_sub_of_le p] at a
  refine ⟨invPower t (y+y),t^h,mix,v,by positivity,?_,?_,?_,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right tp (by omega))⟩
  · rw [mul_assoc,mv _ (by omega)]
    exact (million_shift big (by omega : 0+2 ≤ y+y-h)).trans (by simp [invPower,power])
  · rw [mul_assoc,sq (invPower _ _),invPower_mul,mv _ (by omega)]
    exact (million_shift big (by omega : x+x+2 ≤ (y+y+(y+y))-h)).trans u
  rw [sq (invPower _ _),invPower_mul]
  have a := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (t^h))
  rw [mv _ (by omega)] at a
  exact (million_shift big (by omega : x+x-h+2 ≤ y+y)).trans a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
