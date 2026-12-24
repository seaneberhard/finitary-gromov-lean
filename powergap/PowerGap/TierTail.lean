/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCeiling

/-! The total tail of the weighted recursion at a variable cutoff. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {β : ℝ}
set_option exponentiation.threshold 25000000
variable {t d j k l m a u : ℕ}

omit [DecidableEq I] in
theorem tier_tail (lo : 3 ≤ u) (big : 6000001 ≤ t) (dim : d ≤ t^3000001)
    (p : 0 ≤ β) (cost : (Fintype.card I:ℝ)*β ≤ power t (u-1)) :
    (d:ℝ)*weight (2*β) (dust (I := I) (t^u)) ≤ (power t 1500)⁻¹ := by
  rw [weight_dust,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (power_pos big _),one_mul]
  have f := absorb_exp p (t^(u-1)) cost
  have e : power t 1500 ≤ tower t (u-1) :=
    strong_dim big (Nat.pow_le_pow_right (by omega) (by omega)) _ (by omega)
  have w := strong_dim big dim (u-1) (by omega)
  refine (mul_le_mul (mul_le_mul w f (by positivity) (tower_pos _ _).le)
    e (power_pos big _).le (mul_nonneg (tower_pos _ _).le (pow_nonneg (tower_pos _ _).le 8))).trans ?_
  change tower t (u-1) * (tower t (u-1))^8 * tower t (u-1) ≤ tower t u
  rw [← pow_succ',← pow_succ]
  exact tower_raise big (by omega) (by omega)

theorem tier_dust (lo : 3 ≤ u) (hi : u ≤ 383065) (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    2*(tower t 383115)⁻¹ ≤ ((2:ℝ)^(t^u))⁻¹ ∧ (d:ℝ)*(2*(tower t 383115)⁻¹) ≤ 1 := by
  have m : 2 ≤ tower t u := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big _ (by omega))
  have a : 2*(tower t 383115)⁻¹ ≤ (tower t u)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right m (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by omega) (by omega)))
  exact ⟨a,(mul_le_mul (strong_dim big dim u (by omega)) a
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) (tower_pos _ _).le).trans_eq
      (mul_inv_cancel₀ (tower_pos _ _).ne')⟩


end CutGram

end Sketch
end BGT.Gap.Power.Rotations
