/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalLog

/-! The fixed number of iterations, the marked price and the terminal logarithmic loss fit in the auxiliary parameter. -/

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

set_option exponentiation.threshold 50000000
variable {t i b : ℕ}
set_option exponentiation.threshold 50000000
variable {v u d B L R A : ℕ}

theorem local_wage (big : 6000001 ≤ t) (lo : t^14350000 ≤ u) (base : u ≤ v^2) :
    4*cardRate t^1422003 ≤ v ∧
    4*cardRate t^1422003*t^16 ≤ u := by
  have pp : 0 < t := by omega
  have a : 4*cardRate t^1422003 ≤ t^7110016 := by
    unfold cardRate
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ t)).trans_eq (by rw [← pow_succ'])
  constructor
  · have h := Nat.pow_le_pow_left a 2
    rw [← pow_mul] at h
    by_contra! e
    exact (Nat.pow_lt_pow_left e (by decide : (2:ℕ) ≠ 0)).not_ge
      (h.trans ((Nat.pow_le_pow_right pp (by decide : 7110016*2 ≤ 14350000)).trans
        (lo.trans base)))
  refine (Nat.mul_le_mul_right _ a).trans ?_
  rw [← pow_add]
  exact (Nat.pow_le_pow_right pp (by decide : 7110016+16 ≤ 14350000)).trans lo

theorem local_endpoint (vg : 16 ≤ v) (base : u ≤ v^2) (b : 0 < B) :
    (u^3000001)^3 < (v/2)^40000000*B := by
  have z : v ≤ (v/2)^2 := by
    have a : v ≤ 3*(v/2) := by omega
    exact a.trans (by rw [sq];exact Nat.mul_le_mul_right _ (by omega))
  have t := Nat.pow_le_pow_left (base.trans (Nat.pow_le_pow_left z 2)) (3000001*3)
  rw [← pow_mul,← pow_mul] at t
  rw [← pow_mul]
  exact lt_of_le_of_lt t ((Nat.pow_lt_pow_right (by omega : 1 < v/2)
    (by decide : 2*2*(3000001*3) < 40000000)).trans_le (Nat.le_mul_of_pos_right _ b))

end Sketch
end BGT.Gap.Power.Rotations
