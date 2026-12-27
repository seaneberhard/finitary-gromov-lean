/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDetectClique

/-! The cost of the clique fits in half the initial entropy. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem clique_bill (d n : ℕ) :
    n*(n*(2^d*2^84+1)^n) ≤ 2^((d+87)*n) := by
  have a : 2^d*2^84+1 ≤ 2^(d+85) := by
    rw [← pow_add,show d+85=d+84+1 by omega,pow_succ 2 (d+84)]
    have e : 0 < 2^(d+84) := by positivity
    omega
  have e : n ≤ 2^n := Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul e (Nat.mul_le_mul e (Nat.pow_le_pow_left a _))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  exact le_of_eq (by congr 1;ring)

theorem clique_cost {i H : ℕ} (big : 120000000 ≤ t) (p : 0 < d)
    (s : d*t^27187900 ≤ H) (l : i ≤ 13850000) : allCost d t i ≤ 2^(H/2) := by
  have b : 0 < d*t^13202560 := Nat.mul_pos p (pow_pos (by omega) _)
  have u : d*t^13202560+87 ≤ d*t^(13202560+1) := by
    rw [pow_succ t 13202560,← mul_assoc]
    nlinarith only [big,b]
  refine (clique_bill _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ u) (show 2 ≤ t by omega)).trans ?_
  rw [mul_assoc d,← pow_add,mul_assoc d,← pow_succ]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))).trans s

end Front
end BGT.Gap.Power.Rotations
