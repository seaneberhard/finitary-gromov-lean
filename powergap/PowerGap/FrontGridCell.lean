/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridDepth

/-! An entry grid shared by the terminal volume bound and each smaller test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


def gridCount (d : ℕ) := 10^52*d

theorem ProbeSpace.large (s : ProbeSpace t) : 10^160 ≤ t :=
  s.1.trans (Nat.log_le_self _ _)

theorem grid_count_le (s : ProbeSpace t) (d : ℕ) : gridCount d ≤ t*d :=
  Nat.mul_le_mul_right _ (le_trans (by decide) s.large)

theorem grid_bound (big : 120000000 ≤ t) (s : ProbeSpace t)
    (dp : 0 < d) (dim : d ≤ t^58260000) :
    8*(gridCount d+1)*gridCount d+1 ≤ 2^(t^2) := by
  have kp : 0 < gridCount d := by unfold gridCount; positivity
  have k := (grid_count_le s d).trans (Nat.mul_le_mul_left _ dim)
  rw [← pow_succ'] at k
  have a : 8*(gridCount d+1)*gridCount d+1 ≤ 17*gridCount d^2 := by
    nlinarith only [kp]
  refine a.trans ((Nat.mul_le_mul (by omega : 17 ≤ t) (Nat.pow_le_pow_left k 2)).trans ?_)
  rw [← pow_mul,← pow_succ']
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self : t < 2^t).le _).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem grid_last_base (d : ℕ) : 8*gridCount d+1 ≤ 8*(gridCount d+1)*gridCount d+1 := by
  nlinarith only [Nat.zero_le ((gridCount d)^2)]

end Front
end BGT.Gap.Power.Rotations
