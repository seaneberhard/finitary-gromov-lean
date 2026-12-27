/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDescentEnd

/-! An integral base adapted to the dimension of the surviving block. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


structure Adjusted (t d u : ℕ) : Prop where
  big : 120000000 ≤ t
  low : t^27 ≤ u
  high : u^4 ≤ t^120
  floor : u^1503779*t^13219999 ≤ d
  top : d ≤ u^1503779*t^13220000

theorem fit_floor (g : ProbeSpace t) (big : 120000000 ≤ t) (p : 0 < x)
    (a : x^1503779*t^13220000 < d) :
    (x+1)^1503779*t^13219999 ≤ d := by
  have l : 2^1503779 ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_trans (by decide : 1503779 ≤ 10^160) g.1)).trans
      (Nat.pow_log_le_self 2 (by omega))
  refine le_trans ?_ a.le
  have w := Nat.pow_le_pow_left (show x+1 ≤ x*2 by omega) 1503779
  refine (Nat.mul_le_mul_right _ w).trans ?_
  rw [mul_pow,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  exact (Nat.mul_le_mul_right _ l).trans_eq (pow_succ' t 13219999).symm

theorem fit_ceiling (big : 120000000 ≤ t) (f : u^1503779*t^13219999 ≤ d)
    (hi : d ≤ t^58260000) : u^4 ≤ t^120 := by
  have tp : 0 < t := by omega
  have e : u^1503779 ≤ t^45040001 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos tp 13219999)
    rw [← pow_add]
    exact f.trans hi
  apply le_of_pow_le_pow_left₀ (by decide : (375944:ℕ) ≠ 0) (by omega)
  rw [← pow_mul,← pow_mul]
  by_cases a : 0 < u
  · exact (Nat.pow_le_pow_right a (by decide : 4*375944 ≤ 1503779)).trans
      (e.trans (Nat.pow_le_pow_right tp (by decide)))
  rw [show u=0 by omega,zero_pow (by decide : 4*375944 ≠ 0)]
  exact Nat.zero_le _

theorem adjust (g : ProbeSpace t) (big : 120000000 ≤ t) (lo : t^53999000 < d)
    (hi : d ≤ t^58260000) : ∃ u, Adjusted t d u := by
  have tp : 0 < t := by omega
  have m : ∃ x : ℕ, d ≤ x^1503779*t^13220000 := by
    exact ⟨d,(Nat.le_self_pow (by decide) d).trans
      (Nat.le_mul_of_pos_right _ (pow_pos tp _))⟩
  let u := Nat.find m
  have a : d ≤ u^1503779*t^13220000 := Nat.find_spec m
  have b : t^27 < u := by
    by_contra! e
    apply lo.not_ge
    refine (a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _))).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right tp (by decide)
  have c : 0 < u-1 := by have := Nat.le_self_pow (by decide : 27 ≠ 0) t; omega
  have f : (u-1)^1503779*t^13220000 < d :=
    lt_of_not_ge (Nat.find_min m (show u-1 < u by omega))
  have r := fit_floor g big c f
  rw [Nat.sub_add_cancel (show 1 ≤ u by omega)] at r
  exact ⟨u,big,b.le,fit_ceiling big r hi,r,a⟩

end Front
end BGT.Gap.Power.Rotations
