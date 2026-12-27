/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnEnergy

/-! Word lengths for the normal commutator argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem height_const (big : 120000000 ≤ t) (l : n ≤ 80000) (h : 2 ≤ k) :
    n ≤ heightN t k := by
  rw [← Nat.cast_le (α:=ℝ),height_cast]
  exact le_trans (by exact_mod_cast l : (n:ℝ) ≤ 80000) (tower_big (by omega) _ h)

theorem height_factor (big : 120000000 ≤ t) (l : n ≤ heightN t k) (j₀ : 2 ≤ k)
    (h : k < m) (small : j ≤ 80000) : j*n ≤ heightN t m := by
  refine (Nat.mul_le_mul (height_const big small j₀) l).trans ?_
  rw [← sq]
  exact height_raise big h (by omega)

theorem window_add (big : 120000000 ≤ t) (η : ℝ) (p : 2 ≤ k)
    (a : n ≤ k) (b : k < m) : windowN t k η + windowN t n η ≤ windowN t m η := by
  refine (Nat.add_le_add_left (window_mono big a η) _).trans ?_
  rw [← two_mul]
  exact window_mul big b (height_const big (by decide) p) η

theorem normal_span (big : 120000000 ≤ t) (le : n ≤ heightN t 22708000) (η : ℝ) :
    n*(3*windowN t 22718000 η) ≤ windowN t 22720000 η ∧
    windowN t 22720000 η + 2*windowN t 22718000 η ≤ reachNear t η ∧
    (n:ℝ) ≤ tower t 22722000 := by
  refine ⟨?_,?_,?_⟩
  · rw [mul_left_comm,← mul_assoc]
    exact window_mul big (by decide) (height_factor big le (by decide) (by decide) (by decide)) η
  · have r := window_mono big (by decide : 22718000 ≤ 22720000) η
    refine le_trans (by omega : _ ≤ 3*windowN t 22720000 η) ?_
    exact window_mul big (by decide : 22720000 < 22724000)
      (height_const big (by decide) (by decide)) η
  rw [← height_cast]
  exact_mod_cast le.trans (height_le big (by decide : 22708000 ≤ 22722000))

end Front
end BGT.Gap.Power.Rotations
