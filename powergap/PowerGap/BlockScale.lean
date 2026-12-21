/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AdAverage

/-! Use the same integer scale for the number of separated infinitesimal directions and for the cost of the approximate centralizer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e d : ℕ}

/-- An integer exponent locating the dimension to within a factor of t. -/
structure BlockScale (t d e : ℕ) : Prop where
  lo : 1619995 ≤ e
  hi : e ≤ 3000001
  lower : t^e ≤ d
  upto : d ≤ t^(e+1)
  log_eq : Nat.log t d = e

theorem locate_block (big : 6000001 ≤ t)
    (small : t^1619995 ≤ d) (large : d ≤ t^3000001) :
    ∃ e, BlockScale t d e := by
  have h : 1 < t := by omega
  have p : 0 < d := lt_of_lt_of_le (pow_pos (by omega : 0 < t) _) small
  refine ⟨Nat.log t d, Nat.le_log_of_pow_le h small, ?_, Nat.pow_log_le_self t p.ne',
    (Nat.lt_pow_succ_log_self h d).le,rfl⟩
  exact (Nat.log_mono_right large).trans_eq (Nat.log_pow h _)

theorem BlockScale.split_eq (s : BlockScale t d e) : splitSize t d = Rotations.splitAt e := by
  rw [splitSize,s.log_eq]

theorem BlockScale.remaining (s : BlockScale t d e) : splitSize t d + 2046 ≤ e := by
  have h := s.lo
  rw [s.split_eq]
  unfold Rotations.splitAt
  split <;> omega

theorem scale_sum (a : 1619995 ≤ e) (b : e ≤ 3000001) :
    (3000042-e)+(2*e+2-70200)+1 = e+2929845 := by omega

theorem scale_power (big : 6000001 ≤ t) (a : 1619995 ≤ e) (b : e ≤ 3000001) :
    t^(3000042-e)*(8*t^(2*e+2-70200)) ≤ t^(e+2929845) := by
  rw [Nat.mul_left_comm,← pow_add,← scale_sum a b,pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

end Sketch
end BGT.Gap.Power.Rotations
