/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalFitUnits

/-! Compare the ambient, logarithmic, word and displacement scales. -/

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
set_option exponentiation.threshold 25000000
variable {v u d B L R A : ℕ}

theorem local_inputs (big : 6000001 ≤ t) (lo : t^14800000 ≤ u) (hi : u ≤ 2^t) :
    t^4 ≤ u^3000001 ∧ u^3000001 ≤ (2^t)^14800000 ∧ t^12 ≤ u^795700 ∧
    120000000*u^795700 ≤ u^795875 ∧ 104*u^795700+t^7 ≤ 2^(t^2) ∧
    t^8 ≤ u^795875 ∧ 0 < u^795700 := by
  have tp : 0 < t := by omega
  have a := (Nat.le_self_pow (by decide : (14800000:ℕ) ≠ 0) t).trans lo
  have up : 0 < u := by omega
  have b : t^12 ≤ u^795700 := (Nat.pow_le_pow_right tp
    (by decide : 12 ≤ 14800000)).trans (lo.trans (Nat.le_self_pow
      (by decide : (795700:ℕ) ≠ 0) u))
  have q : 120000000 ≤ u := (by decide : 120000000 ≤ 6000001^2).trans ((Nat.pow_le_pow_left
    big 2).trans ((Nat.pow_le_pow_right tp (by decide : 2 ≤ 14800000)).trans lo))
  have c : 120000000*u^795700 ≤ u^795875 :=
    (Nat.mul_le_mul_right (u^795700) q).trans ((pow_succ' u 795700).symm.trans_le
      (Nat.pow_le_pow_right up (by decide : 795700+1 ≤ 795875)))
  refine ⟨(Nat.pow_le_pow_right tp (by decide : 4 ≤ 14800000)).trans (lo.trans
      (Nat.le_self_pow (by decide : (3000001:ℕ) ≠ 0) u)),
    (Nat.pow_le_pow_left hi 3000001).trans (Nat.pow_le_pow_right (by positivity) (by decide)),
    b,c,?_,(Nat.pow_le_pow_right tp (by decide : 8 ≤ 12)).trans (b.trans
      (Nat.pow_le_pow_right up (by decide))),by positivity⟩
  have w := (Nat.pow_le_pow_right tp (by decide : 7 ≤ 12)).trans b
  refine le_trans (by omega : 104*u^795700+t^7 ≤ u^795875) ((Nat.pow_le_pow_left hi _).trans ?_)
  rw [← pow_mul,sq t]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

end Sketch
end BGT.Gap.Power.Rotations
