/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalFitCount
public import PowerGap.TightRound

/-! Round a smaller recursion parameter while keeping the same factor of dimensional slack. -/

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

theorem root_bounds (large : 6000003 ≤ Q) (low : Q ≤ T) (hi : T ≤ u)
    (e₀ : 2771800 ≤ e) (dim : u^e*Q^3000001 ≤ T^3000001) :
    ∃ v : ℕ, Q ≤ v ∧ v < T ∧
      2*u^(e-1163850)*Q^3000001 ≤ v^3000001 ∧ u ≤ v^2 ∧ v^3000001 ≤ u^1836152 := by
  have up : 0 < u := by omega
  have qp : 0 < Q := by omega
  have h : Q^3000001 ≤ 2*u^(e-1163850)*Q^3000001 := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨v,vq,a,b⟩ := Fractional.round (by decide : 0 < 3000001) (by omega) h
  have vp : 0 < v := by omega
  have d : u^(e-1163850)*Q^3000001*u^1163850 = u^e*Q^3000001 := by
    rw [mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega)]
  have bound : v^3000001 ≤ 4*(u^(e-1163850)*Q^3000001) := b.trans_eq (by ring)
  refine ⟨v,vq,?_,a,?_,?_⟩
  · have z : 4 < u^1163850 := lt_of_lt_of_le (by omega : 4 < u)
      (Nat.le_self_pow (by decide) u)
    have w := Nat.mul_lt_mul_of_pos_left z (by positivity : 0 < u^(e-1163850)*Q^3000001)
    rw [d,mul_comm _ 4] at w
    by_contra! r
    exact (bound.trans_lt (w.trans_le dim)).not_ge (Nat.pow_le_pow_left r _)
  · by_contra! z
    have g := Nat.pow_lt_pow_left z (by decide : (3000001:ℕ) ≠ 0)
    rw [← pow_mul,mul_comm 2,pow_mul] at g
    have y : u^3000001 ≤ (u^(e-1163850))^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right up (by omega)
    have f : u^(e-1163850) ≤ v^3000001 := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < Q^3000001)).trans a)
    exact g.not_ge (y.trans (Nat.pow_le_pow_left f 2))
  have j : u^(e-1163850)*Q^3000001 ≤ u^1836151 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos up 1163850)
    rw [d,← pow_add]
    exact dim.trans (Nat.pow_le_pow_left hi _)
  exact bound.trans ((Nat.mul_le_mul (by omega : 4 ≤ u) j).trans_eq (by rw [← pow_succ']))

end Sketch
end BGT.Gap.Power.Rotations
