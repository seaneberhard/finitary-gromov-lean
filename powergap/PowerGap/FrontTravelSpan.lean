/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontLawBudget

/-! The auxiliary comparison law fits inside the word window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


def travelSteps (t d : ℕ) :=
  heightN t 22714000*(t^27187999*d^2+0+1)

theorem travel_span (big : 120000000 ≤ t) (dim : d ≤ t^58260000) (η : ℝ) :
    windowN t 22712000 η * travelSteps t d ≤ windowN t 22716000 η := by
  have h : 6000001 ≤ t := by omega
  have c : t^27187999*d^2+0+1 ≤ heightN t 22714000 := by
    rw [← Nat.cast_le (α:=ℝ),height_cast]
    obtain ⟨p,m,_⟩ := pair_room big
    have one : 2 ≤ pairScale t := by linarith
    have a := (show (d:ℝ) ≤ power t 58260000 from Nat.cast_le.mpr dim).trans m
    have c := ((power_mono h (by decide : 27187999 ≤ (58260000:ℕ)))).trans m
    have q : 1 ≤ pairScale t := by linarith
    rw [add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow d]
    calc
      _ ≤ pairScale t*(pairScale t)^2+1 :=
        add_le_add (mul_le_mul c (pow_le_pow_left₀ (by positivity) a _) (by positivity)
          (zero_le_one.trans q)) le_rfl
      _ ≤ pairScale t ^ 4 := by
        rw [← pow_succ' _ 2,show (2:ℕ)+1=3 by decide,pow_succ' _ 3]
        linarith only [one_le_pow₀ q (n:=3),
          mul_le_mul_of_nonneg_right one (show 0 ≤ pairScale t^3 by positivity)]
      _ ≤ _ := tower_raise h (by decide) (by omega)
  have b : travelSteps t d ≤ heightN t 22715000 := by
    refine (Nat.mul_le_mul_left (heightN t 22714000) c).trans ?_
    rw [← sq]
    exact height_raise big (by decide) (by omega)
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (window_mono big (by decide : 22712000 ≤ 22715000) η)).trans
    (window_mul big (by decide) b η)

end Front
end BGT.Gap.Power.Rotations
