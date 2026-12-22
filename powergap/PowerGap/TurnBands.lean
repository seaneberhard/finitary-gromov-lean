/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleCost
public import PowerGap.RankLines

/-! Use more orientations in larger dimension and charge their accumulated errors at the actual dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t d : ℕ}

def turns (t d : ℕ) := min 1600 ((Nat.log t d-1535919)/1014+2)
def turnRank (t d : ℕ) := 507*turns t d - 8
def turnError (t d : ℕ) := 507*turns t d + 1

theorem turns_bound (t d : ℕ) : 2 ≤ turns t d ∧ turns t d ≤ 1600 := by
  unfold turns
  omega

theorem turns_target (t d : ℕ) : turnRank t d+8 ≤ 507*turns t d := by
  have := turns_bound t d
  unfold turnRank
  omega

theorem turns_fee (big : 6000001 ≤ t) (rank : t^1535996 ≤ d) :
    8*power t ((splitSize t d) + turnError t d) ≤ (d:ℝ) := by
  have n := Nat.le_log_of_pow_le (by omega : 1 < t) rank
  have u : (splitSize t d) + turnError t d < Nat.log t d := by
    have h := (rank_lines n).2
    unfold turnError turns
    omega
  have v : 0 < d := (pow_pos (by omega : 0 < t) 1535996).trans_le rank
  exact (power_gain big u (by norm_num)).trans (Nat.cast_le.mpr (Nat.pow_log_le_self t v.ne'))

theorem turns_fit (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    d ≤ t^(1535919+(turnRank t d+turnRank t d)) := by
  have v : 1 < t := by omega
  have n := (Nat.log_mono_right dim).trans_eq (Nat.log_pow v _)
  refine (Nat.lt_pow_succ_log_self v d).le.trans (Nat.pow_le_pow_right (by omega) ?_)
  unfold turnRank turns
  omega

end Sketch
end BGT.Gap.Power.Rotations
