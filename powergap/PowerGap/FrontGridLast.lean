/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridCost

/-! The terminal bound for the sequence of product covers. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem grid_last (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^58260000) (A : ℕ) :
    2^(t^22680000*4)*(8*gridCount d+1)^(d^2) < 2^(t^(A+4*t+2)) := by
  have tp : 0 < t := by omega
  have h := (grid_last_base d).trans (grid_bound big s dp dim)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have v : d^2*t^4 ≤ t^(A+4*t+2) := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dim 2)).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right tp (by omega)
  exact lt_trans (Nat.lt_succ_self _) (grid_overhead big (by omega) v
    (Nat.le_mul_of_pos_left _ tp))

end Front
end BGT.Gap.Power.Rotations
