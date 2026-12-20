/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LocalChunkReduce

/-! All the auxiliary records and the costs of the marked summands together consume at most half of the current exponent. -/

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

variable {u v α β γ d w : ℕ}

theorem mark_charge (pos : 0 < v) (wage : 4*w ≤ v) (rate : α*v^2 ≤ β)
    (mark : β*j ≤ v*γ) :
    4*w*(α*j) ≤ γ := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ v*(v*(α*j)) := Nat.mul_le_mul_left v (Nat.mul_le_mul_right _ wage)
    _ = α*v^2*j := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ rate).trans mark

theorem next_payment (big : 2 ≤ t)
    (old : 2^γ ≤ u^w) (paid : u ≤ 2^α*(b^(t^4)*2^β))
    (x : 4*w*α ≤ γ) (y : 4*w*β ≤ γ) :
    2^γ ≤ b^(w*t^5) := by
  have s := old.trans (Nat.pow_le_pow_left paid w)
  rw [mul_left_comm (2^α) _ _,← pow_add,mul_pow,← pow_mul,← pow_mul] at s
  have p := Nat.pow_le_pow_left s 2
  rw [← pow_mul,mul_pow,← pow_mul,← pow_mul] at p
  have q : (α+β)*w*2 ≤ γ := by nlinarith only [x,y]
  have h : 2^γ ≤ b^(t^4*w*2) := by
    rw [pow_mul,sq] at p
    exact Nat.le_of_mul_le_mul_right
      (p.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) q))) (by positivity)
  by_cases g : w = 0
  · simpa [g] using old
  have z : 0 < b := by
    have a := Nat.lt_of_lt_of_le (by decide : 0 < 2) big
    by_contra! e
    have r : b = 0 := by omega
    rw [r,zero_pow (by positivity)] at h
    exact (by positivity : 0 < 2^γ).not_ge h
  exact h.trans (Nat.pow_le_pow_right z (by
    rw [show w*t^5 = t^4*w*t by ring]
    exact Nat.mul_le_mul_left _ big))

end Sketch
end BGT.Gap.Power.Rotations
