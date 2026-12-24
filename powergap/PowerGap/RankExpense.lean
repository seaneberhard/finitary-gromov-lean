/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RankBlock
public import PowerGap.RankStages

/-! After a scalar restriction, the discarded corner is affordable at the prescribed rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 25000000

variable {t i j d : ℕ}


variable {v r h : ℕ}

theorem second_price (big : 6000001 ≤ t) (rank : t^v ≤ d) (lo : 1875300 ≤ v)
    (fit : r+r+1 ≤ v+1512397) (low : h ≤ 2) :
    h*t^(cellIndex t d)+(18+3)*(h*t^r*(h*t^r)) ≤ d*t^1512397 := by
  have tp : 0 < t := by omega
  have debit : 2*(h*t^(cellIndex t d)) ≤ d*t^1512397 :=
    cell_payment big ((Nat.pow_le_pow_right tp (by omega : 1512396 ≤ v)).trans rank) low
  have last : 2*((18+3)*(h*t^r*(h*t^r))) ≤ t^v*t^1512397 := by
    rw [show 2*((18+3)*(h*t^r*(h*t^r))) = (42*h*h)*(t^r*t^r) by ring,
      ← pow_add,← pow_add]
    have b : 42*h*h ≤ t := by
      have u := Nat.mul_le_mul (Nat.mul_le_mul_left 42 low) low
      omega
    exact (Nat.mul_le_mul_right _ b).trans
      ((pow_succ' t _).symm.le.trans (Nat.pow_le_pow_right tp fit))
  have bound := last.trans (Nat.mul_le_mul_right _ rank)
  omega

theorem second_room (big : 6000001 ≤ t) (rank : t^v ≤ d) (fit : r < v) :
    3*t^r ≤ d := by
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' t r).symm.le.trans ((Nat.pow_le_pow_right (by omega) fit).trans rank))

theorem second_left (big : 6000001 ≤ t) {n a : ℕ} (rank : t^(a+1) ≤ d) (fit : r < a)
    (low : h ≤ 2) (loss : d ≤ n+h*t^r) : t^a ≤ n := by
  have p : 0 < t := by omega
  have b : h*t^r ≤ t^a :=
    (Nat.mul_le_mul_right _ (low.trans (by omega : 2 ≤ t))).trans
      ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right p fit))
  have c := power_add (k := a+1) (a := a) (b := a) (by omega : 2 ≤ t)
    (by omega) (by omega)
  omega

variable {I F E : Type} [Finite I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 6000001 ≤ t} {ρ : ℝ}
variable [DecidableEq (Rot F)]

theorem SecondBlock.scale (a : SecondBlock big i r ρ s A) (high : t^1875300 < finrank ℝ F) :
    let e := Nat.log t (finrank ℝ F)
    t^e ≤ finrank ℝ F ∧ 1875300 ≤ e ∧ r + 1 < e ∧ r + r + 1 ≤ e + 1512397 := by
  have p : 1 < t := by omega
  have lo := Nat.le_log_of_pow_le p high.le
  have hi := (Nat.log_mono_right (b := t) a.dim).trans_eq (Nat.log_pow p 3000001)
  have pos : 0 < finrank ℝ F := (pow_pos (by omega : 0 < t) _).trans_le a.rank
  rw [a.range]
  exact ⟨Nat.pow_log_le_self _ pos.ne',lo,blockRank_budget lo hi⟩

theorem SecondBlock.room (a : SecondBlock big i r ρ s A) (high : t^1875300 < finrank ℝ F) : 3*t^r ≤ finrank ℝ F := by
  obtain ⟨base,_,low,_⟩ := a.scale high
  exact second_room big base (by omega)

theorem SecondBlock.price (a : SecondBlock big i r ρ s A) (high : t^1875300 < finrank ℝ F) (low : h ≤ 2) :
    h*t^(cellIndex t (finrank ℝ F))+(18+3)*(h*t^r*(h*t^r)) ≤ finrank ℝ F*t^1512397 := by
  obtain ⟨base,lo,_,fit⟩ := a.scale high
  exact second_price big base lo fit low

theorem SecondBlock.remaining (a : SecondBlock big i r ρ s A) (high : t^1875300 < finrank ℝ F) (low : h ≤ 2)
    (loss : finrank ℝ F ≤ d+h*t^r) :
    t^1512396 ≤ d ∧ t^1875299 ≤ d ∧ t^r ≤ t^(splitSize t d) := by
  obtain ⟨base,lo,small,_⟩ := a.scale high
  have p : 1 < t := by omega
  let e := Nat.log t (finrank ℝ F)
  have z : t^(e-1) ≤ d :=
    second_left big (by rw [show e-1+1 = e by unfold e;omega]; exact base)
      (by unfold e;omega) low loss
  have long : 1875300 ≤ e := Nat.le_log_of_pow_le p high.le
  refine ⟨(Nat.pow_le_pow_right (by omega) (by omega)).trans z,
    (Nat.pow_le_pow_right (by omega) (by omega)).trans z,?_⟩
  rw [a.range,blockRank_agrees lo]
  exact Nat.pow_le_pow_right (by omega) (splitAt_mono (Nat.le_log_of_pow_le p z))

end BGT.Gap.Power.Rotations
