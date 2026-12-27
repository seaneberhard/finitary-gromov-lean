/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyTariff

/-! Room for the repeated doubling of bit losses in each of the two numerical cases. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem net_reserve (big : 120000000 ≤ t) (dp : 0 < d)
    (bits : d*t^27187900 ≤ H) (h : 2^n ≤ t^z)
    (length : z+1 ≤ 20000000) (fit : z+k+1 ≤ 27187900) :
    2*(2^n*(netPay t H d k+t^4)+2) ≤ H := by
  have tp : 0 < t := by omega
  have a : t*(2^n*(H/testCount t)) ≤ H := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ ?_).trans (Nat.mul_div_le H (testCount t))
    unfold testCount
    exact (Nat.mul_le_mul_left _ h).trans (by rw [← pow_succ'];exact Nat.pow_le_pow_right tp length)
  have b : t*(2^n*(d*t^k)) ≤ H := by
    rw [show t*(2^n*(d*t^k))=d*(t*(2^n*t^k)) by ring]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))).trans ?_
    rw [← pow_add,← pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp fit)).trans bits
  have c : t*(2^n*t^4) ≤ H := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)).trans ?_
    rw [← pow_add,← pow_succ']
    exact (Nat.pow_le_pow_right tp (by omega)).trans ((Nat.le_mul_of_pos_left _ dp).trans bits)
  have q : 1 ≤ t^4 := pow_pos tp _
  have w := Nat.mul_le_mul_left (2^n) q
  rw [mul_one] at w
  have e : 1 ≤ 2^n := pow_pos (by decide : 0 < (2:ℕ)) n
  have l (x : ℕ) (p : t*x ≤ H) : 16*x ≤ H :=
    (Nat.mul_le_mul_right _ (by omega : 16 ≤ t)).trans p
  have A := l _ a
  have B := l _ b
  have C := l _ c
  rw [netPay,mul_add (2^n),mul_add (2^n),mul_add (2^n),mul_one]
  omega

end Front
end BGT.Gap.Power.Rotations
