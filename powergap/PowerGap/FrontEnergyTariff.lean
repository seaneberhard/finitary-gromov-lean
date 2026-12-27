/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontEnergyIterate

/-! Charging relative to the actual size of the net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


def netPay (t H d k : ℕ) := H/testCount t+1+d*t^k

theorem net_recoup (big : 120000000 ≤ t)
    (slow : testCount t*Nat.log 2 x ≤ (testCount t+1)*Nat.log 2 y)
    (ne : y ≠ 0) (pr : y ≤ z*2^(d*t^k)) : x ≤ 2^netPay t (Nat.log 2 y) d k*z := by
  have tp : 0 < testCount t := by unfold testCount; positivity
  have b := Nat.mod_add_div (Nat.log 2 y) (testCount t)
  have f := Nat.mod_lt (Nat.log 2 y) tp
  have r : Nat.log 2 x ≤ Nat.log 2 y+Nat.log 2 y/testCount t := by
    by_contra! e
    have h := Nat.mul_le_mul_left (testCount t) (Nat.succ_le_of_lt e)
    rw [add_mul,one_mul] at slow
    rw [Nat.succ_eq_add_one,mul_add,mul_one,mul_add] at h
    omega
  have g : x ≤ 2^(Nat.log 2 x+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  refine g.trans ((Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right r 1)).trans ?_)
  rw [netPay,add_assoc (Nat.log 2 y),pow_add,pow_add _ _ (d*t^k)]
  have a := Nat.pow_log_le_self 2 ne
  exact (Nat.mul_le_mul_right _ (a.trans pr)).trans_eq (by ring)

end Front
end BGT.Gap.Power.Rotations
