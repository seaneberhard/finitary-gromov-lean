/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OpeningCell
public import PowerGap.CommonGuard

/-! Numerical budgets for simultaneous tests on the first, shorter interval. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {J K : E →L[ℝ] E}
  {V W U : Rot E} {H T : Submodule ℝ (E ⊗[ℝ] E)}
  {r s δ ε : ℝ} {L l k t e j m n : ℕ}

set_option exponentiation.threshold 1200000

theorem opening_motion {v : ℕ} (top : v ≤ 40565) (big : 600001 ≤ t) (j e : ℕ) :
    power t (2*v) * intermediate t j ≤ invPower t (openIndex e+2) := by
  have := openIndex_range e
  have a := (inter_step t j).le.trans (dyadic_small _ _)
  rw [invPower,← one_div,le_div_iff₀ (power_pos big _),mul_right_comm,power_mul]
  exact (mul_le_mul_of_nonneg_right
    (polynomial_le_tower big (by omega : 2*v+(openIndex e+2) ≤ 10000000) 4 (by decide)) (dyadic_pos _ _).le).trans a

end Sketch
end BGT.Gap.Power.Rotations
