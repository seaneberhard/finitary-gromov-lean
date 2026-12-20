/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JetRoom

/-! The length and tolerance inequalities for obtaining a common subspace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t d : ℕ}

def coreH (t : ℕ) : ℕ := 2^(t^60)
def coreM (t : ℕ) : ℕ := 2^(t^45)

theorem coreH_cast (t : ℕ) : (coreH t:ℝ) = tower t 60 := by
  rw [coreH,tower,Nat.cast_pow,Nat.cast_ofNat]

theorem coreM_cast (t : ℕ) : (coreM t:ℝ) = tower t 45 := by
  rw [coreM,tower,Nat.cast_pow,Nat.cast_ofNat]

theorem core_room (big : 6000001 ≤ t) :
    8/(coreH t:ℝ) ≤ ((tower t 50)⁻¹)^2 := by
  rw [coreH_cast,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) 2),
    one_mul]
  exact (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
    (tower_raise big (by decide : 50 < 51) (by omega)) (sq_nonneg _) (tower_pos _ _).le).trans
    (radix_product big (by decide) (by decide))

theorem core_walk (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    (d:ℝ) * (5*(coreM t:ℝ)*(tower t 50)⁻¹)^2 ≤ 1 := by
  rw [coreM_cast,← div_eq_mul_inv,div_pow,← mul_div_assoc,
    div_le_iff₀ (pow_pos (tower_pos _ _) _),one_mul]
  have a : 5*tower t 45 ≤ tower t 46 :=
    (mul_le_mul_of_nonneg_right ((by norm_num : (5:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (tower_pos t 45).le).trans (radix_product big (by decide) (by decide))
  refine le_trans ?_ (le_self_pow₀ (tower_one t 50) (by decide : 2 ≠ 0))
  exact (mul_le_mul (strong_dim big dim 3 (by decide))
    ((pow_le_pow_left₀ (by have := tower_pos t 45; positivity) a 2).trans
      (tower_raise big (by decide : 46 < 47) (by omega))) (sq_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide))

theorem core_many (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    4*(d:ℝ) < (coreM t:ℝ)*((tower t 40)⁻¹)^2 := by
  rw [coreM_cast,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
  have a : 4*(d:ℝ) < tower t 4 := by
    have h := (mul_le_mul ((by norm_num : (8:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))
      (strong_dim big dim 3 (by decide)) (Nat.cast_nonneg _) (tower_pos _ _).le).trans
      (radix_product big (by decide : 3 < 4) (by decide))
    linarith only [h,tower_pos t 4]
  exact (mul_lt_mul_of_pos_right a (pow_pos (tower_pos _ _) _)).trans_le
    ((mul_le_mul_of_nonneg_left (tower_raise big (by decide : 40 < 41) (by omega))
      (tower_pos t 4).le).trans (radix_product big (by decide) (by decide)))

theorem core_limit (big : 6000001 ≤ t) :
    10*(tower t 40)⁻¹ ≤ (tower t 39)⁻¹ :=
  tower_fraction big (by decide : 3 < 40) (by decide)
    ((by norm_num : (10:ℝ) ≤ 80000).trans (tower_big big 3 (by decide)))

end Sketch
end BGT.Gap.Power.Rotations
