/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeakMedian

/-! Discard the basis vectors for which the projection onto the common exceptional space is too large on average. The discarded fraction fits the cap-counting budget. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 2800000
variable {t : ℕ}

theorem few_large {I : Type} [Fintype I] [Nonempty I] {m : I → ℝ}
    {a b : ℝ} (p : 0 < a) (n : ∀ i, 0 ≤ m i) (c : univ.expect m ≤ b*a) :
    ∃ s : Finset I, (s.card:ℝ) ≤ (Fintype.card I:ℝ)*b ∧ ∀ i ∉ s, m i ≤ a := by
  classical
  let s := univ.filter fun i => a < m i
  refine ⟨s,?_,fun i hi => le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)] at c
  have u : (s.card:ℝ)*a = ∑ _j ∈ s, a := by rw [sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ p
  rw [u]
  refine le_trans ?_ (c.trans_eq (by ring))
  exact (sum_le_sum (fun j hj => (mem_filter.mp hj).2.le)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => n _)

theorem few_budget (big : 600001 ≤ t) {m d : ℕ}
    (r : m ≤ 2*t^295630) (dim : t^299398 ≤ d) :
    (m:ℝ)*(8/(d:ℝ)) ≤ testBias t/16*invPower t 2502 := by
  have rp : 0 < (d:ℝ) := lt_of_lt_of_le (power_pos big 299398) (Nat.cast_le.mpr dim)
  have z : (m:ℝ) ≤ 2*power t 295630 := by unfold power; exact_mod_cast r
  have v : 0 < testBias t := invPower_pos big 1219
  have w := invPower_pos big 2502
  rw [← mul_div_assoc,div_le_iff₀ rp]
  refine (mul_le_mul_of_nonneg_right z (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show power t 299398 ≤ (d:ℝ) from Nat.cast_le.mpr dim)
    (show 0 ≤ testBias t/16*invPower t 2502 by positivity))
  rw [testBias,div_mul_eq_mul_div,invPower_mul,invPower,div_mul_eq_mul_div,
    le_div_iff₀ (by norm_num),← div_eq_inv_mul,le_div_iff₀ (power_pos big _)]
  rw [show 2*power t 295630*8*16*power t (1219+2502) =
    256*(power t 295630*power t (1219+2502)) by ring,power_mul]
  exact power_gain big (by decide) (by norm_num)

theorem few_removed (big : 600001 ≤ t) :
    2*invPower t 2502 + 2*((tower t 10)⁻¹)^2 ≤ invPower t 2500 := by
  have p := tower_pos t 10
  have v := inv_pos.mpr p
  have g : ((tower t 10)⁻¹)^2 ≤ invPower t 2502 := by
    refine (sq_le v.le ((inv_le_one₀ p).mpr (tower_one _ _))).trans ?_
    exact (inv_le_inv₀ p (power_pos big _)).mpr (polynomial_le_tower big (by decide) _ (by decide))
  linarith only [g,invPower_gain big (by decide : 2500 < 2502)
    (by norm_num : (4:ℝ) ≤ 600001)]

end Sketch
end BGT.Gap.Power.Rotations
