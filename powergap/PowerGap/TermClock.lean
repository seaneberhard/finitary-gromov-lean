/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TermRadius

/-! A logarithmic parameter gives sufficient precision on the first transfer. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 120000000
variable {u t d e k j i l n w a b : ℕ} {x y : ℝ}


def firstTurn (t : ℕ) : ℕ := 2^(t^8)
def bothTurns (t : ℕ) := firstTurn t + firstTurn t

theorem first_turn_le (big : 6000001 ≤ t) (lo : t^14600000 ≤ u) :
    bothTurns t ≤ 2^(u^2) := by
  have tp : 0 < t := by omega
  have f := (Nat.pow_le_pow_right tp (by decide : 8 ≤ 14600000)).trans lo
  have up := (Nat.le_self_pow (by decide) _).trans lo
  have j := Nat.mul_le_mul_right u (by omega : 2 ≤ u)
  rw [bothTurns,firstTurn,← two_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by rw [sq];omega)

theorem first_clock (big : 6000001 ≤ t) (lo : t^14600000 ≤ u) (hi : u^2 ≤ 2^t) :
    t^4 ≤ u^17000000 ∧ u^17000000 ≤ (2^t)^14600000 ∧ u^806580+t^7 ≤ 2^(t^2) := by
  have tp : 0 < t := by omega
  have up := (pow_pos tp _).trans_le lo
  have ut := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) u).trans hi
  have a := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 14600000)).trans lo
  have b := (Nat.le_self_pow (by decide : (14600000:ℕ) ≠ 0) _).trans lo
  refine ⟨(Nat.pow_le_pow_right tp (by decide : 4 ≤ 14600000)).trans
    (lo.trans (Nat.le_self_pow (by decide) _)),?_,?_⟩
  · refine (Nat.pow_le_pow_right up (by decide : 17000000 ≤ 2*14600000)).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left hi _
  have c := Nat.le_self_pow (by decide : (806580:ℕ) ≠ 0) u
  have d := Nat.mul_le_mul_right (u^806580) (show 2 ≤ u by omega)
  refine (show u^806580+t^7 ≤ u*u^806580 by omega).trans ?_
  rw [← pow_succ']
  refine (Nat.pow_le_pow_left ut _).trans ?_
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem first_errors (big : 6000001 ≤ t) (lo : t^14600000 ≤ u) :
    (bothTurns t:ℝ)*termE u 807120+invPower (u^17000000) 5 ≤ invPower u 72000000 ∧
    6*((bothTurns t:ℝ)*termE u 807120)+2*termE u 807580+
      ((bothTurns t:ℝ)*termE u 40+(bothTurns t:ℝ)*termE u 40) ≤ ((2:ℝ)^(t^8))⁻¹ ∧
    (firstTurn t:ℝ)*termE u 807120 ≤ termE u 806820 := by
  have b := big.trans ((Nat.le_self_pow (by decide) _).trans lo)
  have f : (bothTurns t:ℝ) ≤ tower u 2 := by
    rw [← Summand.tower_nat]
    exact Nat.cast_le.mpr (first_turn_le big lo)
  have h : (bothTurns t:ℝ)*termE u 807120 ≤ termE u 806820 :=
    tower_fraction b (by decide) (by decide) f
  have a : (bothTurns t:ℝ)*termE u 40 ≤ termE u 4 :=
    tower_fraction b (by decide) (by decide) f
  have r := (terminal_radius b).2.2.2
  refine ⟨(add_le_add h le_rfl).trans r,?_,(mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_add_right (firstTurn t) _)) (termE_pos _ _).le).trans h⟩
  have j : t^8 ≤ u^2 := ((Nat.pow_le_pow_right (by omega : 0 < t)
    (by decide : 8 ≤ 14600000)).trans lo).trans (Nat.le_self_pow (by decide) _)
  refine le_trans ?_ (wordEps_mono j)
  change _ ≤ termE u 2
  linarith only [a,h,termE_mono b (by decide : 4 ≤ 806820),
    termE_mono b (by decide : 4 ≤ 807580),
    termE_gain b (by decide : 2 < 4) (by decide),termE_pos u 4]

end Sketch
end BGT.Gap.Power.Rotations
