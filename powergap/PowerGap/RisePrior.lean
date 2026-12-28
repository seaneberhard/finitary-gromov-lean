/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPriceGrid
public import PowerGap.FrontExponents

/-! Changing the base of the new arbitrary-centre bound to use it as a packing input. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 400000000

theorem extended_prior {T : ℕ} (big : 2000000000 ≤ T)
    (given : ∀ t ≥ T, ∀ y ≥ t,
      CoveredProducts (2^(t^27187999)) (t^68241880) (2^(y^95429880)) (y^95430392)) :
    Prior (T^23) 1195220 4195244 := by
  intro t ht u hu E _ _ _ _ W B
  have a := (Nat.le_self_pow (by decide : (23:ℕ) ≠ 0) T).trans ht
  have tp : 0 < t := by omega
  have up : 0 < u := by omega
  have low : T^68241880 ≤ t^3000000 := by
    refine le_trans ?_ (Nat.pow_le_pow_left ht _)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨x,xT,lo,hi⟩ := Fractional.round (by decide) (by omega : 2*68241880+1 ≤ T) low
  have xl : x^68241880 ≤ t^3000001 := by
    rw [show (3000001:ℕ) = 3000000+1 by decide,pow_succ' t 3000000]
    exact hi.trans (Nat.mul_le_mul_right _ (by omega))
  have len : x^27187999 ≤ t^1195220 := grid_lower tp (by decide) xl (by decide)
  have cap : x^95430392 ≤ t^4195244 := grid_lower tp (by decide) xl (by decide)
  have price : x^95430392 ≤ u^(4195244+4) :=
    (cap.trans (Nat.pow_le_pow_left hu _)).trans (Nat.pow_le_pow_right up (by decide))
  obtain ⟨y,yx,yl,yh⟩ := Fractional.round (by decide) (by omega : 2*95430392+1 ≤ x) price
  have yv : y^95430392 ≤ u^4195249 := by
    rw [show (4195249:ℕ)=4195244+4+1 by decide,pow_succ' u (4195244+4)]
    exact yh.trans (Nat.mul_le_mul_right _ (by omega))
  have cheap : y^95429880 ≤ u^4195244 := grid_lower up (by decide) yv (by decide)
  exact cover_weaken (given x xT y yx) (by positivity)
    (Nat.pow_le_pow_right (by decide) len) lo cheap yl W B

end Front
end BGT.Gap.Power.Rotations
