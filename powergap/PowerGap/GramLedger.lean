/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramFlow

/-! Elementary bounds for closing the two generating-function inequalities. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

structure Ledger (H : ℕ) (β d j r η : ℝ) : Prop where
  level : 1 ≤ H
  base : 0 ≤ β
  size : 1 ≤ d
  count : 0 ≤ j
  tiny : η ≤ 1/1000000
  pairs : (H:ℝ)*j*β^2 ≤ η
  cross : (H:ℝ)*j*β*d⁻¹ ≤ η
  harmonic : β*(r+j)^2*d⁻¹ ≤ η

variable {d j r η : ℝ}

theorem Ledger.positive (c : Ledger H β d j r η) : 0 ≤ η :=
  le_trans (by have := c.count; positivity) c.pairs

theorem Ledger.cost (c : Ledger H β d j r η) :
    ordinaryCost H (2*β) d j ≤ 17000*η := by
  unfold ordinaryCost
  linarith only [c.pairs,c.cross,c.positive]

theorem Ledger.price (c : Ledger H β d j r η) :
    ordinaryCost H (2*β) d j ≤ 1/2 := by
  linarith only [c.cost,c.tiny]

theorem Ledger.joint (c : Ledger H β d j r η) : β*j*d⁻¹ ≤ η := by
  have a := c.count
  have b := c.base
  have m := zero_le_one.trans c.size
  have h : (1:ℝ) ≤ H := by exact_mod_cast c.level
  have g := le_mul_of_one_le_left (by positivity : 0 ≤ β*j*d⁻¹) h
  linarith only [g,c.cross]

theorem Ledger.reduce (c : Ledger H β d j r η)
    {a a₀ x y e w : ℝ} (n : 0 ≤ a) (small : d*e ≤ η)
    (all : x ≤ 3) (extra : y ≤ 51001*η) (empty : a₀ ≤ 64*d⁻¹ + w)
    (start : d*w ≤ 1)
    (ineq : a ≤ 256*(2*β*(4*((r+j)*d⁻¹)^2*x)) +
      32*d⁻¹*(β*(j*(a+a₀)) + 2*y) + e) :
    d*a ≤ 10000000*η := by
  have pos := zero_lt_one.trans_le c.size
  have p := c.base
  have q := c.count
  have z := c.positive
  have cheap := mul_le_mul_of_nonneg_left all
    (by positivity : 0 ≤ 2048*β*((r+j)*d⁻¹)^2)
  have step : a ≤ 6144*β*((r+j)*d⁻¹)^2 +
      32*d⁻¹*(β*(j*(a+a₀)) + 2*y) + e := by linarith only [ineq,cheap]
  have m := mul_le_mul_of_nonneg_left step pos.le
  have g : d*d⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
  have h : d*d⁻¹^2 = d⁻¹ := by rw [sq,← mul_assoc,g,one_mul]
  have pay : β*j*a ≤ d*a/64 := by
    have f : β*j*d⁻¹ ≤ 1/64 := by linarith only [c.joint,c.tiny]
    have w := mul_le_mul_of_nonneg_right f (mul_nonneg pos.le n)
    rw [show β*j*d⁻¹*(d*a) = β*j*a by rw [mul_assoc,inv_mul_cancel_left₀ pos.ne']] at w
    linarith only [w]
  have fr : β*j*a₀ ≤ 65*η := by
    have g₀ : w ≤ d⁻¹ := by
      rw [← one_div,le_div_iff₀ pos,mul_comm]
      exact start
    linarith only [c.joint,mul_le_mul_of_nonneg_left
      (empty.trans (add_le_add le_rfl g₀)) (by positivity : 0 ≤ β*j)]
  have cover : d*a ≤ 6144*(β*(r+j)^2*d⁻¹) + 32*(β*j*a+β*j*a₀+2*y) + d*e := by
    refine m.trans_eq ?_
    rw [mul_add,mul_add,← mul_assoc d,← mul_assoc d,mul_pow]
    ring_nf
    grind
  linarith only [pay,fr,cover,small,extra,c.harmonic,z]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
