/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JetRoom

/-! The extra conjugators and all the digit products stay within the given horizon. Their projected errors are below the required separation. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000

variable {t i j h q k e : ℕ} {r x y d : ℝ}

def digitLength (t e q j : ℕ) :=
  6*orbitLength t q j * (digitRank t e*digitBase t e)

theorem digit_upper (big : 600001 ≤ t) (a₀ : 231597 ≤ e) (b₀ : e ≤ 300000) (q : ℕ) (step : j ≤ t^91920) :
    digitLength t e q j ≤ 2^(t^92180)*(q+1) := by
  have a : 6*(digitRank t e*digitBase t e) ≤ 2^(t^((531600-2*e)+27)) := by
    have v := (mul_le_mul ((by norm_num : (6:ℝ) ≤ 80000).trans (tower_big big ((531600-2*e)+22) (by omega)))
      (digit_count big b₀) (Nat.cast_nonneg _) (tower_pos _ _).le).trans
        (radix_product big (by omega : ((531600-2*e)+22) < ((531600-2*e)+27)) (by omega))
    unfold tower at v
    exact_mod_cast v
  unfold digitLength
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul a (orbit_upper big q step)).trans ?_
  rw [← Nat.mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (power_add (by omega) (by omega) (by decide)))

theorem digit_limit (big : 600001 ≤ t) (a₀ : 231597 ≤ e) (b₀ : e ≤ 300000) (len : q ≤ 2^(t^231390)) (step : j ≤ t^91920) :
    2*digitLength t e q j ≤ 2^(t^231450) := by
  have p : 1 ≤ (2:ℕ)^(t^231390) := one_le_pow₀ (by decide)
  have a : q+1 ≤ 2*2^(t^231390) := by omega
  refine (Nat.mul_le_mul_left 2 (digit_upper big a₀ b₀ q step)).trans ?_
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ a)).trans ?_
  rw [← pow_succ',← pow_add,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have g := power_add (by omega : 2 ≤ t) (by decide : 92180 < 231391)
    (by decide : 231390 < 231391)
  have f : t^231391 + 2 ≤ t^231450 := by
    refine (Nat.add_le_add_left (by omega : 2 ≤ t) _).trans ?_
    simpa only [pow_one] using power_add (by omega : 2 ≤ t)
      (by decide : 231391 < 231450) (by decide : 1 < 231450)
  omega

theorem digit_width (big : 600001 ≤ t) (a₀ : 231597 ≤ e) (b₀ : e ≤ 300000) (hi : i*t^160950 < t^300000) (st : h ≤ 2)
    (error : q*scalarTrack t i h ≤ (tower t 92195)⁻¹) (step : j ≤ t^91920) :
    scalarWidth t i h (digitLength t e q j) ≤ (tower t 92180)⁻¹ := by
  have r : tower t 92195 ≤ ((↑(2^(t^231450):ℕ):ℝ)^100) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (tower_mono big (by decide : 92195 ≤ 231450)).trans
      (le_self_pow₀ (tower_one _ _) (by decide))
  have c := (inv_le_inv₀ ((tower_pos _ _).trans_le r) (tower_pos _ _)).mpr r
  have k : (↑(digitLength t e q j):ℝ) ≤ tower t 92180*((q:ℝ)+1) := by
    unfold tower
    exact_mod_cast digit_upper big a₀ b₀ q step
  have g : digitLength t e q j * scalarTrack t i h ≤ tower t 92180 * (2*(tower t 92195)⁻¹) := by
    refine (mul_le_mul_of_nonneg_right k (track_positive big _ _).le).trans ?_
    rw [mul_assoc,add_mul,one_mul,two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add error (track_margin big hi st)) (tower_pos _ _).le
  unfold scalarWidth
  rw [mul_assoc (8:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left g
    (by norm_num : (0:ℝ) ≤ 8)) (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact small_margin (tower_big big _ (by decide)) (tower_raise big (by decide) (by omega))

end Sketch
end BGT.Gap.Power.Rotations
