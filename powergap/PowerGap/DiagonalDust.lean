/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StrongStages

/-! There is room for the cost of taking the extra trace in the error term. -/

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

set_option exponentiation.threshold 25000000

variable {t d u : ℕ}

theorem diagonal_dust (lo : 3 ≤ u) (hi : u ≤ 426050) (big : 6000001 ≤ t)
    (dim : d ≤ t^3000001) :
    2*((d:ℝ)^2*(tower t 426100)⁻¹) ≤ ((2:ℝ)^(t^u))⁻¹ := by
  have m : 2 ≤ tower t u := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big _ (by omega))
  have h := tower_pos t u
  change _ ≤ (tower t u)⁻¹
  rw [← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) h,one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul m
    (pow_le_pow_left₀ (by positivity) (strong_dim big dim u (by omega)) 2)
      (sq_nonneg _) h.le) h.le).trans ?_
  rw [← pow_succ',← pow_succ]
  exact tower_raise big (by omega) (by omega)

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
