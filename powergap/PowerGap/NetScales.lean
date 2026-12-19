/- Lean proofs for the group growth gap, 18 December 2026.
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
    (cap : k ≤ 10000000) (v : i ≤ 80000) :
    i*power t k ≤ tower t 4 := by
  have h : (i:ℝ) ≤ tower t 3 := (show (i:ℝ) ≤ 80000 by
    exact_mod_cast v).trans (tower_big big _ (by decide))
  exact (mul_le_mul h (polynomial_le_tower big cap 3 (by decide))
    (power_pos big _).le (tower_pos _ _).le).trans
    ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))

theorem inter_room (big : 600001 ≤ t) (j d : ℕ) :
    8*(power t (powerLength t d)*intermediate t j) ≤ resolution t j := by
  have := powerLength_hi t d
  rw [← mul_assoc,← inter_step]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [Nat.cast_ofNat] using dyadic_fits big (powerLength t d) 8 (by omega) (by decide))
      (dyadic_pos _ _).le

theorem last_room (big : 600001 ≤ t) (j : ℕ) :
    2*resolution t (j+1) ≤ intermediate t j := by
  rw [← resolution_step]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 80000).trans
    (tower_big big _ (by decide))) (dyadic_pos _ _).le

theorem resolution_floor (big : 600001 ≤ t) (a : j ≤ t^91920) :
    (tower t 91930)⁻¹ ≤ resolution t j := by
  have p : 1 ≤ t^91920 := Nat.one_le_pow _ _ (by omega)
  have k : 2*j+1 ≤ t^91921 := by
    rw [pow_succ' t 91920]
    exact le_trans (by omega : 2*j+1 ≤ 3*t^91920) (Nat.mul_le_mul_right _ (by omega))
  exact (inv_le_inv₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _)).mpr
    (tensor_power big k (by decide))

theorem orbit_fit (big : 600001 ≤ t) (a : j ≤ t^91920) :
    1+resolution t j/8 ≤ 2^(t^91940)*(resolution t j/8) := by
  have m : 9*tower t 91930 ≤ tower t 91940 := by
    have b := (by norm_num : (9:ℝ) ≤ 80000).trans (tower_big big 91930 (by decide))
    exact (mul_le_mul_of_nonneg_right b (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  have w : (9:ℝ) ≤ tower t 91940 * resolution t j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (resolution_floor big a) (tower_pos _ _).le)
    rw [← div_eq_mul_inv,le_div_iff₀ (tower_pos _ _)]
    exact m
  have d : resolution t j ≤ 1 := dyadic_small _ _
  unfold tower at w
  linarith only [d,w]

theorem fiber_loss (big : 600001 ≤ t) {e : ℕ} (a : 231597 ≤ e) (b : e ≤ 300000) {d : ℕ} (base : t^e ≤ d) :
    d*t^(fineOrder t d)+t^((531600-2*e)+31)*(8*t^(2*e+2-70200)) ≤ d*t^230000 := by
  have v := (Nat.mul_le_mul_right (8*t^(2*e+2-70200))
    (Nat.pow_le_pow_right (by omega : 0 < t)
      (by omega : (531600-2*e)+31 ≤ 300041-e))).trans (scale_power big a b)
  rw [pow_add t e 229844] at v
  refine (Nat.add_le_add le_rfl (v.trans (Nat.mul_le_mul_right _ base))).trans ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (power_add (by omega) (fine_end t d) (by decide))

end Sketch
end BGT.Gap.Power.Rotations
