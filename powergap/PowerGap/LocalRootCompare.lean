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

set_option exponentiation.threshold 1200000
variable {t i b : ℕ}
variable {u v Q T e x y : ℕ}

theorem root_compare (up : 0 < u) (top : v^300001 ≤ u^177752)
    (line : 177752*x ≤ 300001*y) : v^x ≤ u^y := by
  by_contra! e
  have z := Nat.pow_lt_pow_left e (by decide : (300001:ℕ) ≠ 0)
  rw [← pow_mul,← pow_mul,mul_comm x,mul_comm y,pow_mul v] at z
  exact z.not_ge ((Nat.pow_le_pow_left top x).trans
    ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right up line)))

theorem root_prices (up : 0 < u) (top : v^300001 ≤ u^177752) :
    v^495000 ≤ u^293400 ∧ v^194998 ≤ u^116000 :=
  ⟨root_compare up top (by decide),root_compare up top (by decide)⟩

theorem root_final (high : 600001 ≤ u) (top : v^495000 ≤ u^293400)
    (num : m ≤ u^(122500-i)) (cap : i ≤ 36000) :
    (2*v^495000*m + u^300004)*u < u^(416000-i) := by
  have up : 1 < u := by omega
  have x := Nat.mul_le_mul top num
  rw [← pow_add,show 293400+(122500-i) = 415900-i by omega] at x
  have y := Nat.pow_le_pow_right up.le (by omega : 300004 ≤ 415900-i)
  have h : 2*v^495000*m + u^300004 ≤ u^(415901-i) := by
    have a := Nat.mul_le_mul_right (u^(415900-i)) (by omega : 3 ≤ u)
    rw [← pow_succ',show 415900-i+1 = 415901-i by omega] at a
    rw [mul_assoc]
    omega
  refine (Nat.mul_le_mul_right u h).trans_lt ?_
  rw [← pow_succ]
  exact Nat.pow_lt_pow_right up (by omega)

end Sketch
end BGT.Gap.Power.Rotations
