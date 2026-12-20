/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramClose

/-! An exponential moment estimate for the tail of the weighted sum. -/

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

set_option exponentiation.threshold 25000000
variable {t d j k l m a : ℕ}

theorem absorb_exp (p : 0 ≤ β) (k : ℕ) (cost : (j:ℝ)*β ≤ k) :
    (2*(2*β)+1)^j ≤ ((2:ℝ)^k)^8 := by
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (2*(2*β))) j).trans ?_
  rw [← Real.exp_nat_mul]
  have m : (j:ℝ)*(2*(2*β)) ≤ ((k*4:ℕ):ℝ)*1 := by push_cast; linarith only [cost]
  refine (Real.exp_le_exp.mpr m).trans ?_
  rw [Real.exp_nat_mul]
  have a : Real.exp 1 ≤ 2^2 := by
    have w := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at w
    rw [show (1:ℝ) = (2:ℕ)*(1/2:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (w.trans (by norm_num)) _
  refine (pow_le_pow_left₀ (Real.exp_pos _).le a (k*4)).trans ?_
  rw [← pow_mul,← pow_mul,show 2*(k*4) = k*8 by ring]

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
