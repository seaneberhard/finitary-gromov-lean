/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalFitCount

/-! Prices and horizons for a smaller rotation problem. Power comparisons avoid any losses from real rounding. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Rot E} {A B F : E →L[ℝ] E} {x : E} {δ ε a : ℝ} {m l r j : ℕ}
  [DecidableEq (Rot E)] {C K : Finset (Rot E)}

open scoped commutatorElement
omit [FiniteDimensional ℝ E]
variable {W X Y Z : Rot E} {p q k h n : ℕ} {η ρ σ : ℝ}

set_option exponentiation.threshold 25000000
variable {t i b : ℕ}
variable {u v Q T e x y : ℕ}

theorem root_compare (up : 0 < u) (top : v^3000001 ≤ u^1836152)
    (line : 1836152*x ≤ 3000001*y) : v^x ≤ u^y := by
  by_contra! e
  have z := Nat.pow_lt_pow_left e (by decide : (3000001:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm x,mul_comm y,pow_mul v] at z
  exact z.not_ge ((Nat.pow_le_pow_left top x).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right up line)))

theorem root_prices (up : 0 < u) (top : v^3000001 ≤ u^1836152) :
    v^1899999 ≤ u^1163700 ∧ v^1899998 ≤ u^1163700 :=
  ⟨root_compare up top (by decide),root_compare up top (by decide)⟩

theorem root_final (high : 6000001 ≤ u) (top : v^1899999 ≤ u^1163700)
    (num : m ≤ u^(1164100-i)) (cap : i ≤ 370000) (large : 2771800 ≤ e) :
    (2*u^(e-1163850)*(2*v^1899999)*m + u^3000004)*u < u^(e+1164000-i) := by
  have up : 1 < u := by omega
  have x := Nat.mul_le_mul_left (u^(e-1163850)) (Nat.mul_le_mul top num)
  rw [← pow_add,← pow_add,show e-1163850+(1163700+(1164100-i)) = e+1163950-i by omega] at x
  have y := Nat.pow_le_pow_right up.le (by omega : 3000004 ≤ e+1163950-i)
  have h : 2*u^(e-1163850)*(2*v^1899999)*m + u^3000004 ≤ u^(e+1163951-i) := by
    have a := Nat.mul_le_mul_right (u^(e+1163950-i)) (by omega : 5 ≤ u)
    rw [← pow_succ',show e+1163950-i+1 = e+1163951-i by omega] at a
    rw [show 2*u^(e-1163850)*(2*v^1899999)*m = 4*(u^(e-1163850)*(v^1899999*m)) by ring]
    omega
  refine (Nat.mul_le_mul_right u h).trans_lt ?_
  rw [← pow_succ]
  exact Nat.pow_lt_pow_right up (by omega)

end Sketch
end BGT.Gap.Power.Rotations
