/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalFitAux

/-! The local test at a finer polynomial resolution. The cardinality parameter is unchanged. -/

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

set_option exponentiation.threshold 90000000
variable {t i b : ℕ}
set_option exponentiation.threshold 90000000
variable {v u d B L R A : ℕ}

theorem terminal_endpoint (vg : 16 ≤ v) (reach : u^3 ≤ v) (b : 0 < B) :
    (u^18000000)^3 < (v/2)^40000000*B := by
  have z : v ≤ (v/2)^2 := by
    have a : v ≤ 3*(v/2) := by omega
    exact a.trans (by rw [sq];exact Nat.mul_le_mul_right _ (by omega))
  have p := Nat.pow_le_pow_left (reach.trans z) 18000000
  rw [← pow_mul,← pow_mul,mul_comm 3 18000000] at p
  rw [← pow_mul]
  exact lt_of_le_of_lt p ((Nat.pow_lt_pow_right (by omega : 1 < v/2)
    (by decide : 2*18000000 < 40000000)).trans_le (Nat.le_mul_of_pos_right _ b))

theorem terminal_inputs (big : 6000001 ≤ t) (lo : t^13900000 ≤ u) (hi : u^2 ≤ 2^t) :
    t^4 ≤ u^18000000 ∧ u^18000000 ≤ (2^t)^13900000 ∧ t^12 ≤ u^887000 ∧
    120000000*u^887000 ≤ u^887300 ∧ 104*u^887000+t^7 ≤ 2^(t^2) ∧
    t^8 ≤ u^887300 ∧ 0 < u^887000 := by
  have tp : 0 < t := by omega
  have up := (pow_pos tp _).trans_le lo
  have weak := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) u).trans hi
  have b : t^12 ≤ u^887000 := (Nat.pow_le_pow_right tp
    (by decide : 12 ≤ 13900000)).trans (lo.trans (Nat.le_self_pow
      (by decide : (887000:ℕ) ≠ 0) u))
  have q : 120000000 ≤ u := (by decide : 120000000 ≤ 6000001^2).trans ((Nat.pow_le_pow_left
    big 2).trans ((Nat.pow_le_pow_right tp (by decide : 2 ≤ 13900000)).trans lo))
  have c : 120000000*u^887000 ≤ u^887300 :=
    (Nat.mul_le_mul_right (u^887000) q).trans ((pow_succ' u 887000).symm.trans_le
      (Nat.pow_le_pow_right up (by decide : 887000+1 ≤ 887300)))
  refine ⟨(Nat.pow_le_pow_right tp (by decide : 4 ≤ 13900000)).trans (lo.trans
      (Nat.le_self_pow (by decide : (18000000:ℕ) ≠ 0) u)),
    ?_, b,c,?_,(Nat.pow_le_pow_right tp (by decide : 8 ≤ 12)).trans (b.trans
      (Nat.pow_le_pow_right up (by decide))),by positivity⟩
  · rw [show 18000000 = 2*9000000 by decide,pow_mul]
    exact (Nat.pow_le_pow_left hi _).trans (Nat.pow_le_pow_right (by positivity) (by decide))
  have w := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 12)).trans b
  refine le_trans (by omega : 104*u^887000+t^7 ≤ u^887300) ((Nat.pow_le_pow_left weak _).trans ?_)
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

end Sketch
end BGT.Gap.Power.Rotations
