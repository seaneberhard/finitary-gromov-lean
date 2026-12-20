/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.NetScales

/-! The counting scale remains coarser than the original cover, even with a zero design length parameter. The additive one is paid for by the scalar track bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t q i j h k n N l : ℕ}

theorem track_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2) :
    blockTrack t i h ≤ (tower t 1164925)⁻¹ := by
  have b := tower_big big 1165035 (by decide)
  have a := (stepError_hold (le_trans (by norm_num) b) (block_δ big i).le
    (block_limit big i) st).2
  have g := ((stageCount_range big hi).2.trans_lt (by norm_num : (1:ℝ)/80000 < 1))
  change 20*tower t 1165035^6*blockTrack t i h ≤ _ at a
  have m : tower t 1164925 ≤ 20*tower t 1165035^6 := by
    refine (tower_mono big (by decide : 1164925 ≤ 1165035)).trans ?_
    have k := le_self_pow₀ (tower_one t 1165035) (by decide : (6:ℕ) ≠ 0)
    exact k.trans (le_mul_of_one_le_left (pow_nonneg (tower_pos _ _).le _) (by norm_num))
  rw [← one_div,le_div_iff₀ (tower_pos _ _),mul_comm]
  exact (mul_le_mul_of_nonneg_right m (track_positive big _ _).le).trans (a.trans g.le)

theorem length_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 1164925)⁻¹) (step : j ≤ t^1164650) :
    orbitLength t q j * blockTrack t i h ≤ tower t 1164810 * (2*(tower t 1164925)⁻¹) := by
  have a : (↑(orbitLength t q j):ℝ) ≤ tower t 1164810*((q:ℝ)+1) := by
    unfold tower
    exact_mod_cast orbit_upper big q step
  refine (mul_le_mul_of_nonneg_right a (track_positive big _ _).le).trans ?_
  rw [mul_assoc,add_mul,one_mul,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add error (track_margin big hi st)) (tower_pos _ _).le

theorem small_margin {x y : ℝ} (p : 80000 ≤ x) (b : x^3 ≤ y) :
    16*(x*(2*y⁻¹)) + 2*y⁻¹ ≤ x⁻¹ := by
  have a : 0 < x := by linarith
  have c := (pow_pos a 3).trans_le b
  rw [← mul_assoc x,← mul_assoc (16:ℝ),← add_mul,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ c a,one_mul]
  refine le_trans ?_ b
  nlinarith only [mul_le_mul_of_nonneg_right p (sq_nonneg x),mul_le_mul_of_nonneg_right p a.le,a]

theorem width_margin (big : 6000001 ≤ t) (hi : i < stageCount t) (st : h ≤ 2)
    (error : q*blockTrack t i h ≤ (tower t 1164925)⁻¹) (step : j ≤ t^1164650) :
    adjustedWidth t i h (orbitLength t q j) ≤ resolution t j := by
  have r : tower t 1164925 ≤ ((↑(2^(t^1899975):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 1164925 ≤ 1899975)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  unfold adjustedWidth
  rw [mul_assoc (16:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (length_margin big hi st error step)
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact (small_margin (tower_big big _ (by decide)) (tower_raise big (by decide)
    (by omega))).trans (((inv_le_inv₀ (tower_pos _ _) (tower_pos _ _)).mpr
      (tower_mono big (by decide : 1164660 ≤ 1164810))).trans (resolution_floor big step))

end Sketch
end BGT.Gap.Power.Rotations
