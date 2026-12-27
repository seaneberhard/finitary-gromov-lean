/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPackingEnd

/-! An explicit lower limit for the logarithmic auxiliary scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem index_square (k : ℕ) (p : 6 ≤ k) : (k+1)^2 ≤ 2^k := by
  induction k, p using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ 2]
    nlinarith

theorem poly_at (d r : ℕ) (l : 10^160 ≤ d) (s : r^2 ≤ 10^160) : d^r ≤ 2^d := by
  have q : 2^6 ≤ d := le_trans (by decide) l
  have v : 0 < d := lt_of_lt_of_le (by decide) q
  have h := index_square _ ((Nat.le_log_iff_pow_le (by decide : 1<2) v.ne').mpr q)
  have e := h.trans (Nat.pow_log_le_self 2 v.ne')
  have a : (Nat.log 2 d+1)*r ≤ d := by
    nlinarith only [e,s.trans l,sq_nonneg ((Nat.log 2 d+1:ℤ)-r)]
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) d).le r).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) a

theorem probe_explicit {L : ℕ} (m : 10^160 ≤ L) (h : 2^L ≤ t) : ProbeSpace t := by
  have tp : 0 < t := (pow_pos (by decide : 0 < (2:ℕ)) _).trans_le h
  have u := (Nat.le_log_iff_pow_le (by decide : 1<2) tp.ne').mpr h
  exact ⟨m.trans u,(poly_at _ _ (m.trans u) (by decide)).trans (Nat.pow_log_le_self 2 tp.ne')⟩

end Front
end BGT.Gap.Power.Rotations
