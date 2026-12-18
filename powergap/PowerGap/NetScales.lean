/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.LengthScales

/-! Between two consecutive resolutions insert a third scale, leaving room both to count conjugators and to assign translated words injectively to the final net. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t q i j h k n N l : ℕ}

def dyadic (t k : ℕ) := ((tower t 4)^k)⁻¹

def resolution (t j : ℕ) := dyadic t (2*j+1)

def intermediate (t j : ℕ) := dyadic t (2*j+2)

theorem dyadic_pos (t k : ℕ) : 0 < dyadic t k := inv_pos.mpr (pow_pos (tower_pos _ _) _)

theorem dyadic_small (t k : ℕ) : dyadic t k ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (tower_one _ _))

theorem dyadic_step (t k : ℕ) : tower t 4 * dyadic t (k+1) = dyadic t k := by
  rw [dyadic,dyadic,pow_succ',mul_inv,← mul_assoc,mul_inv_cancel₀ (tower_pos _ _).ne',one_mul]

theorem inter_step (t j : ℕ) :
    tower t 4 * intermediate t j = resolution t j := dyadic_step _ _

theorem resolution_step (t j : ℕ) :
    tower t 4 * resolution t (j+1) = intermediate t j := by
  rw [resolution,intermediate,show 2*(j+1)+1=2*j+2+1 by omega,dyadic_step]

theorem dyadic_fits (big : 600001 ≤ t) (k : ℕ) (i : ℕ)
    (cap : k ≤ 1000000) (v : i ≤ 80000) :
    i*power t k ≤ tower t 4 := by
  have h : (i:ℝ) ≤ tower t 3 := (show (i:ℝ) ≤ 80000 by
    exact_mod_cast v).trans (tower_big big _ (by decide))
  exact (mul_le_mul h (polynomial_le_tower big cap 3 (by decide))
    (power_pos big _).le (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem inter_room (big : 600001 ≤ t) (j : ℕ) :
    8*(power t 33000*intermediate t j) ≤ resolution t j := by
  rw [← mul_assoc,← inter_step]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [Nat.cast_ofNat] using dyadic_fits big 33000 8 (by decide) (by decide))
      (dyadic_pos _ _).le

theorem last_room (big : 600001 ≤ t) (j : ℕ) :
    2*resolution t (j+1) ≤ intermediate t j := by
  rw [← resolution_step]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 80000).trans
    (tower_big big _ (by decide))) (dyadic_pos _ _).le

theorem resolution_floor (big : 600001 ≤ t) (a : j ≤ t^16400) :
    (tower t 16410)⁻¹ ≤ resolution t j := by
  have p : 1 ≤ t^16400 := Nat.one_le_pow _ _ (by omega)
  have k : 2*j+1 ≤ t^16401 := by
    rw [pow_succ' t 16400]
    exact le_trans (by omega : 2*j+1 ≤ 3*t^16400) (Nat.mul_le_mul_right _ (by omega))
  exact (inv_le_inv₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _)).mpr
    (tensor_power big k (by decide))

theorem orbit_fit (big : 600001 ≤ t) (a : j ≤ t^16400) :
    1+resolution t j/8 ≤ 2^(t^16420)*(resolution t j/8) := by
  have m : 9*tower t 16410 ≤ tower t 16420 := by
    have b := (by norm_num : (9:ℝ) ≤ 80000).trans (tower_big big 16410 (by decide))
    exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have w : (9:ℝ) ≤ tower t 16420 * resolution t j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (resolution_floor big a) (tower_pos _ _).le)
    rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact m
  have d : resolution t j ≤ 1 := dyadic_small _ _
  unfold tower at w
  linarith only [d,w]

theorem fiber_loss (big : 600001 ≤ t) :
    t^16420*(8*t^567000) ≤ t^583600 := by
  rw [Nat.mul_left_comm,← pow_add]
  have a : 8*t^(16420+567000) ≤ t^(16420+567000+1) := by
    rw [pow_succ' t (16420+567000)]
    exact Nat.mul_le_mul_right _ (by omega)
  exact a.trans (Nat.pow_le_pow_right (by omega) (by decide))

end Sketch
end BGT.Gap.Power.Rotations
