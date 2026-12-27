/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridCell

/-! Covering the local cap and the entry grid without consuming the price margin. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem grid_overhead (big : 120000000 ≤ t) (floor : 53000000 ≤ A)
    (inc : d*t^4 ≤ t^A) (k₀ : k ≤ t*d) :
    t^22680000*4+t^2*k+1 < t^A := by
  have tp : 0 < t := by omega
  have a := Nat.pow_le_pow_right tp (by omega : 22680000+1 ≤ A)
  rw [pow_succ] at a
  have b := (Nat.mul_le_mul_right (t^22680000) (by omega : 16 ≤ t)).trans
    ((mul_comm _ _).le.trans a)
  have c : 2*(t^2*k) ≤ t^A := by
    refine le_trans ?_ inc
    have l := Nat.mul_le_mul (by omega : 2 ≤ t) (Nat.mul_le_mul_left (t^2) k₀)
    exact l.trans_eq (by ring)
  have p : 0 < t^22680000 := by positivity
  omega

theorem grid_cost (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^58260000)
    (floor : 53000000 ≤ A) (inc : d*t^4 ≤ t^A) :
    2*(2^(t^22680000*4)*(8*(gridCount d+1)*gridCount d+1)^gridCount d) < 2^(t^A) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (grid_bound big s dp dim) _)))
  rw [← pow_mul,← pow_add,← pow_succ']
  exact Nat.pow_lt_pow_right (by decide) (grid_overhead big floor inc (grid_count_le s d))

end Front
end BGT.Gap.Power.Rotations
