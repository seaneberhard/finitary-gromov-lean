/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.UpperWitness

/-! Numerical bounds for the spectral cut and the recording cost on its upper subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t k d q : ℕ} {big : 6000001 ≤ t}

theorem mixed_threshold (big : 6000001 ≤ t) (dim : d ≤ t^600000) :
    invPower t 12919+(d:ℝ)*(tower t 5)⁻¹ ≤ invPower t 12918 := by
  have a : (d:ℝ)*(tower t 5)⁻¹ ≤ invPower t 12919 := by
    rw [invPower,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (power_pos big _),
      one_mul]
    refine (mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ power t 600000 from
      Nat.cast_le.mpr dim) (power_pos big _).le).trans ?_
    rw [power_mul]
    exact polynomial_le_tower big (by decide) _ (by decide)
  exact (add_le_add le_rfl a).trans ((two_mul _).symm.le.trans
    (invPower_gain big (by decide) (by norm_num)))

theorem mixed_rank (big : 6000001 ≤ t) (h : (q:ℝ)*(invPower t 12919)^2 ≤ power t 156405) :
    q ≤ t^188000 := by
  rw [invPower_pow,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),power_mul] at h
  exact Nat.cast_le (α := ℝ) |>.mp
    (h.trans (power_mono big (by decide : 156405+12919*2 ≤ 188000)))

theorem mixed_margin (big : 6000001 ≤ t) (k : ℕ) (dim : d ≤ t^300000) :
    2*slack big k 104*d ≤ slack big k 105 := by
  rw [mul_right_comm]
  apply slack_grows big k (by decide)
  have a := weak_dim big dim 5 (by decide)
  have b : 2 ≤ tower t 5 := le_trans (by norm_num) (tower_big big _ (by decide))
  exact (mul_le_mul b a (by positivity) (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem mixed_cut_error (big : 6000001 ≤ t) (k : ℕ) (dim : d ≤ t^600000) :
    (d:ℝ)^2 * (((tower t 5)⁻¹)⁻¹ * slack big k 105) ≤ slack big k 106 := by
  rw [inv_inv,← mul_assoc]
  refine slack_grows big k (by decide) ?_
  have u := (Nat.cast_le (α := ℝ) |>.mpr dim).trans (polynomial_le_tower big (by decide) 5 (by decide))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) u 2)
    (tower_pos t 5).le).trans ?_
  rw [← pow_succ]
  exact tower_raise big (by decide) (by omega)

theorem mixed_record_fits (big : 6000001 ≤ t) (k : ℕ) :
    (tower t 19515)⁻¹+2*slack big k 106 ≤ slack big k 150 := by
  have a : (tower t 19515)⁻¹ ≤ (weak big).δ k := by
    rw [← one_div,div_le_iff₀ (tower_pos _ _),mul_comm]
    linarith only [weak_box big k,weak_delta big k]
  have b : (weak big).δ k ≤ slack big k 106 :=
    le_mul_of_one_le_right (weak_delta big k).le (tower_one _ _)
  linarith only [a,b,slack_grows big k (by decide : 106 < 150)
    (le_trans (by norm_num : (3:ℝ) ≤ 80000) (tower_big big _ (by decide)))]

theorem mixed_record_room (big : 6000001 ≤ t) (dim : q ≤ t^188000) :
    (t^19515+3)*q^2 ≤ t^567857 := by
  have a : t^19515+3 ≤ t^19516 :=
    (Nat.add_le_add_left (by simpa only [pow_one] using (show 3 ≤ t by omega) : 3 ≤ t^1) _).trans
      (power_add (by omega) (by decide) (by decide))
  refine (Nat.mul_le_mul a (Nat.pow_le_pow_left dim 2)).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end Sketch
end BGT.Gap.Power.Rotations
