/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTravelLaw

/-! A common scale for the word lengths in the comparison argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


def heightN (t h : ℕ) := 2^(t^h)
def windowN (t h : ℕ) (η : ℝ) := heightN t h * reachField η (tower t 22830000)

theorem height_cast (t h : ℕ) : (heightN t h : ℝ) = tower t h := by
  simp [heightN,tower]

theorem height_pos (t h : ℕ) : 0 < heightN t h := by unfold heightN; positivity

theorem height_le (big : 120000000 ≤ t) (h : j ≤ k) : heightN t j ≤ heightN t k := by
  rw [← Nat.cast_le (α:=ℝ),height_cast,height_cast]
  exact tower_mono (by omega) h

theorem height_raise (big : 120000000 ≤ t) (h : j < k) (c : m ≤ t) :
    heightN t j^m ≤ heightN t k := by
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow,height_cast,height_cast]
  exact tower_raise (by omega) h c

theorem height_poly (big : 120000000 ≤ t) (bound : n ≤ t^k) (l : k ≤ t^2)
    (large : 3 ≤ j) : n ≤ heightN t j := by
  rw [← Nat.cast_le (α:=ℝ),height_cast]
  exact poly_under big bound l large

theorem window_mono (big : 120000000 ≤ t) (h : j ≤ k) (η : ℝ) :
    windowN t j η ≤ windowN t k η := Nat.mul_le_mul_right _ (height_le big h)

theorem window_mul (big : 120000000 ≤ t) (h : j < k) (u : n ≤ heightN t j) (η : ℝ) :
    n * windowN t j η ≤ windowN t k η := by
  rw [windowN,windowN,← mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_right _ u).trans ((sq _).symm.le.trans (height_raise big h (by omega)))

theorem window_base (t h : ℕ) (η : ℝ) :
    reachField η (tower t 22830000) ≤ windowN t h η :=
  Nat.le_mul_of_pos_left _ (height_pos _ _)

end Front
end BGT.Gap.Power.Rotations
