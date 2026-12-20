/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SecondBlock
public import PowerGap.SecondStages

/-! After a scalar restriction, the discarded corner is affordable in both dimension ranges. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
set_option exponentiation.threshold 1200000

variable {t i j d : ℕ}


variable {v r h : ℕ}

theorem second_price (big : 600001 ≤ t) (rank : t^v ≤ d) (lo : 209698 ≤ v)
    (fit : r+r+1 ≤ v+209698) (low : h ≤ 2) :
    h*t^416090+(18+3)*(h*t^r*(h*t^r)) ≤ d*t^209698 := by
  have tp : 0 < t := by omega
  have first : 2*(h*t^416090) ≤ t^v*t^209698 := by
    rw [← mul_assoc,← pow_add]
    exact (Nat.mul_le_mul_right _ (by omega : 2*h ≤ t)).trans
      ((pow_succ' t 416090).symm.le.trans (Nat.pow_le_pow_right tp (by omega)))
  have last : 2*((18+3)*(h*t^r*(h*t^r))) ≤ t^v*t^209698 := by
    rw [show 2*((18+3)*(h*t^r*(h*t^r))) = (42*h*h)*(t^r*t^r) by ring,
      ← pow_add,← pow_add]
    have b : 42*h*h ≤ t := by
      have u := Nat.mul_le_mul (Nat.mul_le_mul_left 42 low) low
      omega
    exact (Nat.mul_le_mul_right _ b).trans
      ((pow_succ' t _).symm.le.trans (Nat.pow_le_pow_right tp fit))
  exact le_trans (by omega : h*t^416090+(18+3)*(h*t^r*(h*t^r)) ≤ t^v*t^209698)
    (Nat.mul_le_mul_right _ rank)

theorem second_room (big : 600001 ≤ t) (rank : t^v ≤ d) (fit : r < v) :
    3*t^r ≤ d := by
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' t r).symm.le.trans ((Nat.pow_le_pow_right (by omega) fit).trans rank))

theorem second_left (big : 600001 ≤ t) {n a : ℕ} (rank : t^(a+1) ≤ d) (fit : r < a)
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
  {L R : E →ₗᵢ[ℝ] F} {J K : E →L[ℝ] E} {big : 600001 ≤ t} {ρ : ℝ}
variable [DecidableEq (Rot F)]

theorem SecondBlock.room (a : SecondBlock big i r ρ s A) : 3*t^r ≤ finrank ℝ F := by
  rcases a.range with e|⟨e,l⟩
  · exact second_room big a.rank (by omega)
  · exact second_room big l (by omega)

theorem SecondBlock.price (a : SecondBlock big i r ρ s A) (low : h ≤ 2) :
    h*t^416090+(18+3)*(h*t^r*(h*t^r)) ≤ finrank ℝ F*t^209698 := by
  rcases a.range with e|⟨e,l⟩
  · exact second_price big a.rank (by decide) (by omega) low
  exact second_price big l (by decide) (by omega) low

theorem SecondBlock.remaining (a : SecondBlock big i r ρ s A) (low : h ≤ 2)
    (loss : finrank ℝ F ≤ d+h*t^r) :
    t^209697 ≤ d ∧ t^r ≤ t^(splitSize t d) := by
  have p : 0 < t := by omega
  rcases a.range with e|⟨e,l⟩
  · exact ⟨second_left (a := 209697) big a.rank (by omega) low loss,
      Nat.pow_le_pow_right p (e.le.trans (splitSize_lo t d))⟩
  have z := second_left (a := 258500) big l (by omega) low loss
  rw [splitSize_large big z,e]
  exact ⟨(Nat.pow_le_pow_right p (by decide : 209697 ≤ 258500)).trans z,le_rfl⟩

end BGT.Gap.Power.Rotations
