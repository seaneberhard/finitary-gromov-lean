/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPriceGrid

/-! An explicit four-unit step in the power exponent for the price array. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem price_array (big : 120000000 ≤ t) (pd : 0 < D) (sd : D ≤ 6000000)
    (pz : 0 < z) (sz : z ≤ 6000000) (edge : z+4 ≤ r) (top : r ≤ 6000000)
    (floor : 53000000 ≤ A)
    (given : ∀ y ≥ t, ∀ u ≥ y, CoveredProducts (2^(y^w)) (y^D) (2^(u^z)) (u^r))
    (lower : D ≤ x) (time : (x+1)*w ≤ D*22670000)
    (cost : (x+1)*r ≤ D*A) (dim : n ≤ t^x) : GridCovers t n A := by
  have tp : 0 < t := by omega
  obtain ⟨y,ty,lo,hi⟩ := round_grid big le_rfl pd sd (Nat.pow_le_pow_right tp lower)
  have len := grid_lower tp pd hi time
  have high := grid_lower tp pd hi cost
  intro i E _ _ _ _ W B
  have e : y^r ≤ t^(A+4*(i+1)+2) := high.trans (Nat.pow_le_pow_right tp (by omega))
  obtain ⟨u,yu,base,last⟩ := round_grid big ty (by omega) top e
  have k : (A+4*(i+1)+2+1)*z ≤ r*(A+4*i) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ edge)
    rw [add_mul z,mul_comm z,show A+4*(i+1)+2+1 = (A+4*i)+7 by omega,add_mul]
    omega
  exact cover_weaken (given y ty u yu) (by positivity)
    (Nat.pow_le_pow_right (by decide) len) (dim.trans lo) (grid_lower tp (by omega) last k) base W B

end Front
end BGT.Gap.Power.Rotations
