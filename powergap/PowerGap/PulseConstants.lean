/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JetRoom

/-! Polynomial factors absorbed by the lower scale in the commutator argument. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


theorem tower_up (big : 6000001 ≤ t) (a : ℕ) (v : 2 ≤ a) (h : x ≤ 80000) :
    x ≤ tower t a := h.trans (tower_big big a v)

theorem tower_times (big : 6000001 ≤ t) {a b c : ℕ} (x₀ : x ≤ tower t a)
    (y₀ : y ≤ tower t b) (u : a < c) (v : b < c) (z : 0 ≤ y) :
    x*y ≤ tower t c :=
  (mul_le_mul x₀ y₀ z (tower_pos _ _).le).trans (radix_product big u v)

theorem tower_steps (big : 6000001 ≤ t) {a c : ℕ} (h : x ≤ tower t a)
    (u : a < c) (n : k ≤ t) (z : 0 ≤ x) : x^k ≤ tower t c :=
  (pow_le_pow_left₀ z h _).trans (tower_raise big u n)

theorem pulse_fourth (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    16*(d:ℝ)^2 < (tower t 12)^5 := by
  have a : 32*(d:ℝ)^2 ≤ tower t 12 :=
    tower_times big (tower_up big 3 (by decide) (by norm_num))
      (tower_steps big (strong_dim big dim 3 (by decide)) (by decide : 3 < 4)
        (by omega) (by positivity)) (by decide) (by decide) (by positivity)
  refine lt_of_lt_of_le ?_ (le_self_pow₀ (tower_one t 12) (by decide : 5 ≠ 0))
  linarith only [a,tower_pos t 12]

theorem pulse_large (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ)*(52*((d:ℝ)^2+1)^4+2) < (tower t 12)^2 := by
  have h := strong_dim big dim 3 (by decide)
  have a : (d:ℝ)^2+1 ≤ tower t 5 := by
    have x := tower_steps big h (by decide : 3 < 4) (by omega : 2 ≤ t) (by positivity)
    have y : 2*tower t 4 ≤ tower t 5 := tower_times big (tower_up big 3 (by decide)
      (by norm_num)) le_rfl (by decide) (by decide) (tower_pos _ _).le
    linarith only [x,y,tower_one t 4]
  have c : 52*((d:ℝ)^2+1)^4+2 ≤ tower t 7 := by
    have x := tower_steps big a (by decide : 5 < 6) (by omega : 4 ≤ t) (by positivity)
    have y : 54*tower t 6 ≤ tower t 7 := tower_times big (tower_up big 3 (by decide)
      (by norm_num)) le_rfl (by decide) (by decide) (tower_pos _ _).le
    linarith only [x,y,tower_one t 6]
  refine (tower_times big h c (by decide : 3 < 12) (by decide) (by positivity)).trans_lt ?_
  nlinarith only [tower_big big 12 (by decide)]

end Sketch
end BGT.Gap.Power.Rotations
