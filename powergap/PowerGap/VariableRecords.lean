/- Lean proofs for the group growth gap, 21 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ConvexAllowance

/-! Charge for recording a pair of slots in proportion to the selected dimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

set_option exponentiation.threshold 25000000

def columnIndex (t d : ℕ) := (min 3000001 (Nat.log t d)+999-1620000)/2

def pairIndex (t d : ℕ) := 2*columnIndex t d

def cellIndex (t d : ℕ) := max 3237000 (1608001 + 3*columnIndex t d)

variable {t d g e h : ℕ}

theorem cell_mono (le : e ≤ d) : cellIndex t e ≤ cellIndex t d := by
  have grow := Nat.log_mono_right (b := t) le
  unfold cellIndex columnIndex
  omega

theorem cell_base (t d : ℕ) : 3237000 ≤ cellIndex t d := le_max_left _ _

theorem pair_limit (t d : ℕ) : pairIndex t d ≤ 1381000 := by
  unfold pairIndex columnIndex
  omega

theorem record_index (t d : ℕ) : 1608001+(columnIndex t d+pairIndex t d) ≤ cellIndex t d := by
  unfold pairIndex cellIndex
  omega

theorem pair_room (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    t^520*d ≤ t^1619799*t^(pairIndex t d) := by
  have tp : 1 < t := by omega
  have h := (Nat.log_mono_right (b := t) dim).trans_eq (Nat.log_pow tp 3000001)
  refine (Nat.mul_le_mul_left (t^520) (Nat.lt_pow_succ_log_self tp d).le).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by unfold pairIndex columnIndex; omega)

theorem cell_payment (big : 6000001 ≤ t) (rank : t^1619996 ≤ d)
    (low : h ≤ 2) : 2*(h*t^(cellIndex t d)) ≤ d*t^1619997 := by
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (by omega : 2*h ≤ t)).trans ?_
  rw [← pow_succ']
  have tp : 1 < t := by omega
  have dp := (pow_pos (by omega : 0 < t) _).trans_le rank
  have min := Nat.le_log_of_pow_le tp rank
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_log_le_self t dp.ne'))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by unfold cellIndex columnIndex; omega)

theorem column_allowance (e g : ℕ)
    (floor : 3237000 < max 3237000 (1608001 + 3*((min 3000001 e+999-1620000)/2)))
    (threshold : min (e-2051) (min (1618499+(e-1620000)/2) 2306000) ≤ g) :
    max 3237000 (1608001 + 3*((min 3000001 e+999-1620000)/2)) + 3000001*2 + 1 ≤
      e+g+4620000 := by
  have y := lt_of_not_ge (show ¬ 1608001 + 3*((min 3000001 e+999-1620000)/2) ≤ 3237000 by omega)
  rw [max_eq_right y.le]
  by_cases large : 3000001 ≤ e
  · rw [min_eq_left large]
    omega
  rw [min_eq_right (by omega : e ≤ 3000001)]
  have large' : 2700000 ≤ e := by clear threshold; omega
  clear floor y
  have lower : e + 1600000 ≤ 2*g := by
    rw [min_le_iff,min_le_iff] at threshold
    rcases threshold with p|p|p <;> omega
  clear threshold
  omega

theorem cell_price (big : 6000001 ≤ t)
    (threshold : min (Nat.log t d-2051) (min (1618499+(Nat.log t d-1620000)/2) 2306000) ≤ g) :
    3*t^(cellIndex t d) ≤ variablePrice (t^3000001) (t^4620000) (t^3237030) d (t^g) := by
  unfold variablePrice
  have tp : 0 < t := by omega
  by_cases low : cellIndex t d ≤ 3237000
  · refine le_trans ?_ (le_max_left _ _)
    exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right tp (by omega)))
  have dp : d ≠ 0 := by
    intro h
    simp [cellIndex,columnIndex,h] at low
  refine le_trans ?_ (le_max_right _ _)
  rw [Nat.le_div_iff_mul_le (by positivity)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_log_le_self t dp)))
  rw [show 3*t^(cellIndex t d)*(4*(t^3000001)^2) =
    12*(t^(cellIndex t d)*(t^3000001)^2) by ring,
    ← pow_mul,← pow_add,← pow_add,← pow_add]
  refine (Nat.mul_le_mul_right _ (by omega : 12 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right tp (column_allowance _ _ (not_le.mp low) threshold)

theorem main_rank_price (big : 6000001 ≤ t) :
    4*t^3000001*t^3237030 ≤ t^1617949*t^4620000 := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 4 ≤ t))).trans ?_
  rw [← pow_succ',← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end BGT.Gap.Power.Rotations
