/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PenaltyRotation

/-! Reserve a common subspace for all small approximately invariant projections. The choice depends only on the weak alphabet. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 2800000
variable {t k m j q d : ℕ} {big : 600001 ≤ t}

theorem weak_space (big : 600001 ≤ t) (large : t^296248 ≤ d) :
    3*(2*t^284928) ≤ d := by
  have p : 0 < t := by omega
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : 6 ≤ t)).trans
    ((pow_succ' t 284928).symm.le.trans ((Nat.pow_le_pow_right p (by decide)).trans large))

theorem weak_capture_cost (big : 600001 ≤ t) (k : ℕ) (dim : d ≤ t^300000) :
    (d:ℝ)^2 * (((tower t 40)⁻¹)⁻¹*(tower t 30*slack big k 110)) ≤ (weak big).τ k := by
  rw [inv_inv,← mul_assoc (tower t 40),← mul_assoc]
  refine (slack_grows big k (by decide : 110 < 111) ?_).trans
    (slack_bound big k (by decide))
  have c := tower_pos t 40
  have y := tower_pos t 30
  calc
    _ ≤ (tower t 40)^2 * (tower t 40*tower t 40) := by
      gcongr
      · exact strong_dim big dim _ (by decide)
      · exact tower_mono big (by decide)
    _ = (tower t 40)^4 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem weak_capture_small (big : 600001 ≤ t) (dim : d ≤ t^300000) :
    tower t 30*((d:ℝ)*(tower t 40)⁻¹) ≤ ((tower t 10)⁻¹)^2/4 := by
  let B := tower t 30
  have bp : 0 < B := tower_pos _ _
  have c : 4 ≤ B := le_trans (by norm_num) (tower_big big 30 (by decide))
  have d' : (d:ℝ) ≤ B := strong_dim big dim 30 (by decide)
  have a : tower t 10 ≤ B := tower_mono big (by decide)
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,div_div,
    div_le_div_iff₀ (tower_pos _ _) (mul_pos (pow_pos (tower_pos _ _) _) (by norm_num)),one_mul]
  have p := tower_pos t 10
  calc
    _ ≤ B*B*(B^2*B) := by gcongr
    _ = B^5 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem weak_capture_large (big : 600001 ≤ t) (dim : d ≤ t^300000) :
    (d:ℝ) < tower t 30*(((tower t 10)⁻¹)^2/4) := by
  let B := tower t 10
  have bp : 0 < B := tower_pos _ _
  have c : 4 < B := lt_of_lt_of_le (by norm_num) (tower_big big 10 (by decide))
  have d' : (d:ℝ) ≤ B := strong_dim big dim 10 (by decide)
  rw [inv_pow,← one_div,div_div,← mul_div_assoc,mul_one,
    lt_div_iff₀ (mul_pos (pow_pos bp _) (by norm_num))]
  calc
    _ ≤ B*(B^2*4) := by gcongr
    _ < B*(B^2*B) := by gcongr
    _ = B^4 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
