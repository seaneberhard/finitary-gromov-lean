/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WideWords

/-! A fixed decrement in the separation exponent. The mixing parameter is independent of the target separation. -/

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

omit [DecidableEq (Rot E)] in
theorem mixes_relax {a w : ℕ} (big : 6000001 ≤ t)
    (mix : Mixes law (invPower t w)) (fit : a ≤ w) : Mixes law (invPower t a) := by
  intro B M b m s
  exact (mix _ _ b m s).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (invPower_pos big _).le
      (invPower_mono big fit) 2) (by norm_num)))

omit [DecidableEq (Rot E)] in
theorem stair_shell {x h y w d : ℕ} (big : 6000001 ≤ t) (small : 3*d+10 ≤ x)
    (large : d ≤ 59000) (heq : h = 2*d+10) (yeq : x = y+d)
    (fit : x+d+10 ≤ w) (low : invPower t x ≤ ρ) (high : ρ < invPower t y)
    (mix : Mixes law (invPower t w)) (q : ℕ) :
    Feasible law q (coarseBlock t q) ρ (invPower t y) := by
  have tp : 0 < t := by omega
  have u := pow_le_pow_left₀ (invPower_pos big _).le low 2
  have v := pow_le_pow_left₀ ((invPower_pos big _).le.trans low) high.le 2
  rw [sq (invPower _ _),invPower_mul] at u v
  have mv (z : ℕ) (p : h ≤ z) : (↑(t^h:ℕ):ℝ)*invPower t z = invPower t (z-h) := by
    have a := scale_move big h (z-h)
    rwa [Nat.add_sub_of_le p] at a
  have v' := v.trans (invPower_mono big (by omega : x+d+10 ≤ y+y))
  have mix' := mixes_relax big mix (by omega : x+d+10 ≤ w)
  refine ⟨invPower t (x+d+10),t^h,mix',v',by positivity,?_,?_,?_,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right tp (by omega))⟩
  · rw [mul_assoc,mv _ (by omega)]
    exact (million_shift big (by omega : 0+2 ≤ x+d+10-h)).trans (by simp [invPower,power])
  · rw [mul_assoc,sq (invPower _ _),invPower_mul,mv _ (by omega)]
    exact (million_shift big (by omega : x+x+2 ≤ (x+d+10+(x+d+10))-h)).trans u
  rw [sq (invPower _ _),invPower_mul]
  have a := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (t^h))
  rw [mv _ (by omega)] at a
  exact (million_shift big (by omega : x+x-h+2 ≤ y+y)).trans a

end Sampling

end Sketch
end BGT.Gap.Power.Rotations
