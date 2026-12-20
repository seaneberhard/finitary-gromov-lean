/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MeanAscent

/-! The odds for the squared norm increase by a factor of at least 1.999 in each step. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 25000000

theorem odds_gain {x y : ℝ} (h : 0 ≤ x) (p : 0 ≤ ε)
    (room : 320000*ε ≤ x*(1-x))
    (gain : 2*x*(1+x)-19*ε < (1+x)^2*y) :
    15999*x < (8000+7999*x)*y := by
  by_contra! bad
  have q := mul_le_mul_of_nonneg_left bad (sq_nonneg (1+x))
  have r := mul_lt_mul_of_pos_left gain (show 0 < 8000+7999*x by linarith only [h])
  have w := mul_le_mul_of_nonneg_right room (show 0 ≤ 1+x by linarith only [h])
  linarith only [q,r,w,p,mul_nonneg h p ]

theorem odds_step {x y : ℝ} (h : 0 ≤ x) (k : x < 1) (p : y ≤ 1)
    (g : 15999*x < (8000+7999*x)*y) (o : l*(1-x) ≤ x) :
    x ≤ y ∧ (15999/8000)*l*(1-y) ≤ y := by
  have yp : 0 < 8000+7999*x := by linarith only [h]
  constructor
  · apply le_of_mul_le_mul_left _ yp
    linarith only [g,mul_le_mul_of_nonneg_left k.le h]
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr k)
    linarith only [g,mul_le_mul_of_nonneg_right o (sub_nonneg.mpr p)]

theorem score_odds {x y : ℝ} (h : 0 ≤ x) (k : v < 1-x) (p : y ≤ 1)
    (e : 0 ≤ ε) (a : u ≤ x) (b : 0 ≤ v) (c : 320000*ε ≤ u*v)
    (gain : 2*x*(1+x)-19*ε < (1+x)^2*y) (o : l*(1-x) ≤ x) :
    u ≤ y ∧ (15999/8000)*l*(1-y) ≤ y := by
  have i := odds_gain h e
    (c.trans (mul_le_mul a k.le b h)) gain
  have z := odds_step h (by linarith only [k,b]) p i o
  exact ⟨a.trans z.1,z.2⟩

end Sketch
end BGT.Gap.Power.Rotations
