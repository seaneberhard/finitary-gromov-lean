/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPeakMass

/-! Numerical cost of the exceptional set on the radial grid. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

open Disc
variable {N m h k i j t : ℕ} {ρ ε H c : ℝ} {z w : ℂ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Y X : Rot E}

open Submodule ContinuousLinearMap
open scoped Classical
variable {P : Submodule ℝ E} {b : Set ℝ}


theorem wave_room (p : k ≤ t) : t^k ≤ 2^(t^2) := by
  refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le _).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ p)

theorem grid_fees (p : 20 ≤ t) (a : 0 ≤ c) (b : (t:ℝ)^20*c ≤ N) :
    (t:ℝ)^10*((2*(↑(t^2:ℕ):ℝ)+2)*c+N*(1/2)^(t^2)) ≤ N := by
  have q : (20:ℝ) ≤ t := by exact_mod_cast p
  have w : (1:ℝ) ≤ t := by linarith only [q]
  have u : (t:ℝ)^20 ≤ 2^(t^2) := by exact_mod_cast wave_room p
  have z : (t:ℝ)^20*(1/2)^(t^2) ≤ 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr u
  have e : 2*(t:ℝ)^10*(2*(t:ℝ)^2+2) ≤ (t:ℝ)^20 := by
    have f : 8*(t:ℝ)^12 ≤ (t:ℝ)^20 := by
      rw [show 20 = 8+12 by rfl,pow_add]
      exact mul_le_mul_of_nonneg_right ((le_trans (by norm_num) q).trans
        (le_self_pow₀ w (by decide))) (by positivity)
    linarith only [f,pow_le_pow_right₀ w (by decide : 10 ≤ 12)]
  have i : 2*(t:ℝ)^10 ≤ (t:ℝ)^20 := by
    linarith only [e,pow_nonneg (by positivity : (0:ℝ) ≤ t) 12,
      pow_nonneg (by positivity : (0:ℝ) ≤ t) 10]
  have l := (mul_le_mul_of_nonneg_right i (show (0:ℝ) ≤ (1/2)^(t^2) by positivity)).trans z
  rw [Nat.cast_pow]
  linarith only [(mul_le_mul_of_nonneg_right e a).trans b,
    mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) N)]

end Front
end BGT.Gap.Power.Rotations
