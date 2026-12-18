/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Round

/-! A nonintegral growth ratio for the dimension parameter. Only the dimension bound is rounded, independently at each level. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

namespace Fractional

variable {E N : ℕ} {u : ℝ}

def weight (u : ℝ) (i : ℕ) := ⌊((10000:ℝ)^i)^u⌋₊

theorem start (u : ℝ) : weight u 0 = 1 := by simp [weight]

theorem positive (hu : 0 ≤ u) (i : ℕ) : 0 < weight u i :=
  Nat.floor_pos.mpr (one_le_rpow (one_le_pow₀ (by norm_num)) hu)

theorem low (u : ℝ) (i : ℕ) :
    (weight u i:ℝ) ≤ ((10000:ℝ)^i)^u :=
  Nat.floor_le (by positivity)

theorem high (hu : 0 ≤ u) (i : ℕ) :
    ((10000:ℝ)^i)^u ≤ 2*(weight u i:ℝ) := by
  have a : (1:ℝ) ≤ weight u i := Nat.one_le_cast.mpr (positive hu i)
  have b : ((10000:ℝ)^i)^u < (weight u i:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [a,b]

theorem power (ep : 0 < E) (D i : ℕ) :
    weight ((D:ℝ)/E) i ^ E ≤ ((10000:ℕ)^i)^D := by
  have e : (E:ℝ) ≠ 0 := by positivity
  have a := pow_le_pow_left₀ (Nat.cast_nonneg _) (low ((D:ℝ)/E) i) E
  rw [← rpow_mul_natCast (by positivity),div_mul_cancel₀ _ e,rpow_natCast] at a
  exact_mod_cast a

theorem bound (le : u ≤ 2) (i : ℕ) :
    weight u i ≤ ((10000:ℕ)^i)^2 := by
  have a := (low u i).trans (rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10000)) le)
  rw [rpow_two] at a
  exact_mod_cast a

theorem step (hu : 0 ≤ u) (le : u ≤ 2) (i : ℕ) :
    weight u (i+1) ≤ 200000000*weight u i := by
  have a := low u (i+1)
  rw [pow_succ',mul_rpow (by norm_num) (by positivity)] at a
  have b := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10000) le
  rw [rpow_two] at b
  have c := a.trans (mul_le_mul b (high hu i) (by positivity) (by positivity))
  have f : (weight u (i+1):ℝ) ≤ 200000000*weight u i := by linarith only [c]
  exact_mod_cast f

theorem dim (hu : 0 ≤ u) (le : u ≤ 2) (i : ℕ) (hN : 2000000000 ≤ N) :
    4*(2*weight u (i+1)+4) ≤ N*weight u i := by
  have p := positive hu i
  have a := step hu le i
  exact (by omega : 4*(2*weight u (i+1)+4) ≤ 2000000000*weight u i).trans
    (Nat.mul_le_mul_right _ hN)

end Fractional

end BGT.Gap.Power
