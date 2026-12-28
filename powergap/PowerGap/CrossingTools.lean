/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.CrossingScale

/-! Bounds for products, sums and the auxiliary clock. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front
open Sketch ShortProbes
set_option exponentiation.threshold 4000000000

namespace DoubleScreen

variable {u t x d a l k i m h w y b c g R : ℕ}
theorem Scale.pos (s : Scale t x) : 0 < t := by have := s.big; omega
theorem Scale.two (s : Scale t x) : 2 ≤ t := by have := s.big; omega
theorem Scale.up (s : Scale t x) (le : d ≤ h) : t^d ≤ t^h := Nat.pow_le_pow_right s.pos le
theorem Scale.lt (s : Scale t x) (le : d < h) : t^d < t^h := Nat.pow_lt_pow_right s.two le

theorem Scale.raise (s : Scale t x) {i j : ℕ} (v : y ≤ t^i) (le : i ≤ j) : y ≤ t^j :=
  v.trans (s.up le)
theorem Scale.absorb (s : Scale t x) {i j : ℕ} (v : y ≤ b*t^i) (le : i ≤ j) : y ≤ b*t^j :=
  v.trans (Nat.mul_le_mul_left _ (s.up le))

theorem Scale.add (s : Scale t x) (p : y ≤ t^i) (q : b ≤ t^i) : y+b ≤ t^(i+1) := by
  rw [pow_succ]
  exact (Nat.add_le_add p q).trans ((mul_two _).symm.trans_le (Nat.mul_le_mul_left _ s.two))

theorem Scale.sum (s : Scale t x) (p : y ≤ b*t^i) (q : w ≤ b*t^i) : y+w ≤ b*t^(i+1) := by
  rw [pow_succ,← mul_assoc]
  exact (Nat.add_le_add p q).trans ((mul_two _).symm.trans_le (Nat.mul_le_mul_left _ s.two))

theorem power_mul {j : ℕ} (p : y ≤ t^i) (q : b ≤ t^j) : y*b ≤ t^(i+j) := by
  rw [pow_add]; exact Nat.mul_le_mul p q

theorem fee_mul {j : ℕ} (p : y ≤ b*t^i) (q : w ≤ t^j) : y*w ≤ b*t^(i+j) := by
  rw [pow_add,← mul_assoc]
  exact Nat.mul_le_mul p q

theorem Scale.clock (s : Scale t x) : ∃ h₀ : ℕ, 2^h₀=x^10 ∧ h₀ ≤ t := by
  obtain ⟨j,p⟩ := s.dyadic
  have e : 2^(j*10) = x^10 := by rw [pow_mul,p]
  exact ⟨_, e, (Nat.lt_two_pow_self).le.trans (e.trans_le (s.small (by decide)))⟩

theorem Scale.steps (s : Scale t x) : 2*(separationIndex 22000+1) ≤ x := by
  have m : 12^22000 ≤ (2:ℕ)^88000 := by
    rw [show 88000 = (4:ℕ)*22000 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have u : 1 ≤ (2:ℕ)^88000 := Nat.one_le_pow _ _ (by decide)
  refine le_trans ?_ s.huge
  refine le_trans (b:=2^7*2^88000) ?_ ?_
  · unfold separationIndex
    omega
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by decide)

end DoubleScreen

end Front
end BGT.Gap.Power.Rotations
