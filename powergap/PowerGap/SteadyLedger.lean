/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramClose
public import PowerGap.SteadyFlow

/-! Pay the harmonic term after separating the empty remainder. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {H : ℕ} {β d j r η : ℝ}

theorem Ledger.steady (c : Ledger H β d j 0 η)
    {a a₀ x y e w : ℝ} (n : 0 ≤ a) (small : d*e ≤ η)
    {δ : ℝ} (ud : η ≤ δ) (paid : β*(r+j)^2*d⁻¹*x ≤ 3*δ) (extra : y ≤ 51001*η) (empty : a₀ ≤ 64*d⁻¹ + w)
    (start : d*w ≤ 1)
    (ineq : a ≤ 256*(2*β*(4*((r+j)*d⁻¹)^2*x)) +
      32*d⁻¹*(β*(j*(a+a₀)) + 2*y) + e) :
    d*a ≤ 10000000*δ := by
  have pos := zero_lt_one.trans_le c.size
  have p := c.base
  have q := c.count
  have z := c.positive
  have m := mul_le_mul_of_nonneg_left ineq pos.le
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
  have cover : d*a ≤ 2048*(β*(r+j)^2*d⁻¹*x) + 32*(β*j*a+β*j*a₀+2*y) + d*e := by
    refine m.trans_eq ?_
    rw [mul_add,mul_add,← mul_assoc d,← mul_assoc d,mul_pow]
    ring_nf
    grind
  linarith only [pay,fr,cover,small,extra,paid,z,ud]


end CutGram

end Sketch
end BGT.Gap.Power.Rotations
