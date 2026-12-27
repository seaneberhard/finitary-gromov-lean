/- Lean proofs for commutator counting, 22 December 2026.
Apache-2.0. -/
module
public import PowerGap.FrontSieveTraceMark
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Quantizing coefficients at a mesh inverse to j times the root of the sample size. -/

@[expose] public noncomputable section
open Finset
namespace Growth.Sieve

variable {I : Type} [Fintype I] {t : ℕ} {a b c d : ℝ}

def radix (k j : ℕ) := 2*(4*(k+1))*j + 1

def digit (k j : ℕ) (x : ℝ) : Fin (radix k j) :=
  let z := 2*(4*(k+1))*j
  ⟨min z ⌊j*(x+4*((k:ℝ)+1))⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem round_digit {k j : ℕ} (hx : a^2 ≤ 4*((k:ℝ)+1)) :
    (digit k j a).val = ⌊j*(a+4*((k:ℝ)+1))⌋₊ ∧ 0 ≤ j*(a+4*((k:ℝ)+1)) := by
  have kp : 1 ≤ 4*((k:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  have left : 0 ≤ a+4*((k:ℝ)+1) := by linarith only [hx,kp,sq_nonneg (a+1)]
  have right : a+4*((k:ℝ)+1) ≤ 2*(4*((k:ℝ)+1)) := by
    linarith only [hx,kp,sq_nonneg (a-1)]
  refine ⟨min_eq_right ?_, mul_nonneg (Nat.cast_nonneg j) left⟩
  apply Nat.floor_le_of_le
  push_cast
  linarith only [mul_le_mul_of_nonneg_left right (Nat.cast_nonneg (α := ℝ) j)]

theorem compare_digit {k j : ℕ} (hx : a^2 ≤ 4*((k:ℝ)+1)) (hy : b^2 ≤ 4*((k:ℝ)+1))
    (h : digit k j a = digit k j b) : j^2 * (a-b)^2 ≤ 1 := by
  obtain ⟨dx,px⟩ := round_digit (j := j) hx
  obtain ⟨dy,py⟩ := round_digit (j := j) hy
  have eq := congrArg Fin.val h
  rw [dx,dy] at eq
  have bx := Nat.floor_le px
  have byy := Nat.floor_le py
  have ux := Nat.lt_floor_add_one (j*(a+4*((k:ℝ)+1)))
  have uy := Nat.lt_floor_add_one (j*(b+4*((k:ℝ)+1)))
  rw [eq] at bx ux
  have s : 0 ≤ 1-j*(a-b) := by linarith only [ux,byy]
  have t : 0 ≤ 1+j*(a-b) := by linarith only [uy,bx]
  linarith only [mul_nonneg s t]

theorem unit_digit {k j n : ℕ} (hx : (n:ℝ)*a^2 ≤ 4*((k:ℝ)+1))
    (hy : (n:ℝ)*b^2 ≤ 4*((k:ℝ)+1))
    (h : digit k j (Real.sqrt n*a) = digit k j (Real.sqrt n*b)) :
    (j:ℝ)^2 * ((n:ℝ)*(a-b)^2) ≤ 1 := by
  have f (x : ℝ) : (Real.sqrt n*x)^2 = n*x^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have u := compare_digit ((f a).le.trans hx) ((f b).le.trans hy) h
  rw [← mul_sub,f] at u
  exact u

end Growth.Sieve
