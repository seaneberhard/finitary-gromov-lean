/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramLedger

/-! The tail on the restricted tensor is small enough even after multiplication by the marked coefficient. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

open TensorProduct ContinuousLinearMap InnerProductSpace Submodule Function

variable {I W D E : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : OrthonormalBasis D ℝ E} {Q : Submodule ℝ E}
  {q : Finset D} {J K : E →L[ℝ] E} {i : I}

variable {H : ℕ} {d r j β η δ u e : ℝ}

theorem Ledger.restricted_pay (c : Ledger H β d j 0 η)
    (rp : 0 ≤ r) (rank : r ≤ d) (jp : 1 ≤ j) (slots : j ≤ d) (ud : η ≤ δ)
    (paid : β*(r+j)^2*d⁻¹*u^2 ≤ δ) (tail : d*e ≤ η) (epos : 0 ≤ e) :
    β*(r+j)^2*d⁻¹*(2*(u^2+e)) ≤ 3*δ := by
  have p := c.base
  have dp := zero_lt_one.trans_le c.size
  have b : 8*β ≤ 1 := by
    have v := le_mul_of_one_le_left (sq_nonneg β) jp
    nlinarith only [v,c.pairs,c.tiny]
  have q := pow_le_pow_left₀ (by linarith only [rp,jp] : 0 ≤ r+j) (add_le_add rank slots) 2
  have h : β*(r+j)^2*d⁻¹*(2*e) ≤ η := by
    calc
      _ ≤ β*(d+d)^2*d⁻¹*(2*e) := by gcongr
      _ = (8*β)*(d*e) := by field_simp; ring
      _ ≤ 1*(d*e) := mul_le_mul_of_nonneg_right b (by positivity)
      _ ≤ η := by simpa only [one_mul] using tail
  linarith only [paid,h,ud]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
