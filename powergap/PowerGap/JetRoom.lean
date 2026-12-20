/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.JetSizes

/-! All the first-order remainders together and the final separation tolerance cost at most the allowed fraction of a displacement. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t i j h q k e : ℕ} {r x y d : ℝ}

theorem tower_fraction (big : 6000001 ≤ t) {a b c : ℕ} (ha : a < c) (hb : b < c)
    (u : x ≤ tower t a) :
    x * (tower t c)⁻¹ ≤ (tower t b)⁻¹ := by
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right u (tower_pos _ _).le).trans (radix_product big ha hb)

theorem digit_room (big : 6000001 ≤ t) (v : e ≤ 3000001)
    (lo : (tower t 1164660)⁻¹ ≤ x) (hi : x ≤ (tower t ((4900000-2*e)+27))⁻¹) :
    (tower t 1164910)⁻¹ + 2*((digitRank t e*digitBase t e:ℕ)*x)^2 ≤ (tower t 5)⁻¹*x := by
  have a : 2 * (tower t 1164910)⁻¹ ≤ (tower t 5)⁻¹*x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (inv_nonneg.mpr (tower_pos t 5).le))
    rw [← div_eq_mul_inv,← mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _)
      (mul_pos (tower_pos _ _) (tower_pos _ _)),one_mul]
    exact (mul_le_mul ((by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big 1164661 (by decide)))
      (radix_product big (by decide : 5 < 1164661) (by decide))
      (mul_nonneg (tower_pos _ _).le (tower_pos _ _).le) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide))
  have ax : 4 * (↑(digitRank t e*digitBase t e):ℝ)^2 ≤ tower t ((4900000-2*e)+25) :=
    (mul_le_mul ((by norm_num : (4:ℝ) ≤ 80000).trans (tower_big big ((4900000-2*e)+23) (by omega)))
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (digit_count big v) 2).trans
        (tower_raise big (by omega : ((4900000-2*e)+22) < ((4900000-2*e)+23)) (by omega)))
      (sq_nonneg _) (tower_pos _ _).le).trans (radix_product big (by omega) (by omega))
  have p := ((inv_pos.mpr (tower_pos _ _)).trans_le lo).le
  have b : (4*(↑(digitRank t e*digitBase t e):ℝ)^2)*x ≤ (tower t 5)⁻¹ :=
    (mul_le_mul_of_nonneg_left hi (by positivity)).trans
      (tower_fraction big (by omega) (by omega) ax)
  linarith only [a,mul_le_mul_of_nonneg_right b p]

theorem dimension_small (big : 6000001 ≤ t) (p : 0 ≤ d) (dim : d ≤ power t 3000001) :
    4*d ≤ tower t 4 ∧ 2*√d ≤ tower t 4 := by
  have q : 4*power t 3000001 ≤ tower t 4 := by
    simpa only [Nat.cast_ofNat] using dyadic_fits big 3000001 4 (by decide) (by decide)
  have z : √d ≤ power t 3000001 := by
    exact (sqrt_le_iff.mpr ⟨(power_pos big _).le,
      dim.trans (le_self_pow₀ (power_one big _) (by decide))⟩)
  constructor <;> linarith only [p,dim,q,z]

theorem digit_relative (big : 6000001 ≤ t) (_v : e ≤ 3000001) (p : 0 ≤ d) (dim : d ≤ power t 3000001) :
    4*d*(tower t 4)⁻¹ ≤ 1 ∧
    √d*(2*(tower t 5)⁻¹) ≤ (tower t 4)⁻¹ ∧
    √d*(tower t ((4900000-2*e)+30))⁻¹ ≤ (tower t 4)⁻¹ ∧
    √d*(2*(tower t ((4900000-2*e)+30))⁻¹) ≤ (tower t ((4900000-2*e)+27))⁻¹ := by
  obtain ⟨a,b⟩ := dimension_small big p dim
  rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul,
    ← mul_assoc (√d) 2,← mul_assoc (√d) 2,mul_comm (√d) 2]
  refine ⟨a,tower_fraction big (by decide) (by decide) b,?_,
    tower_fraction big (by omega) (by omega) b⟩
  exact tower_fraction big (by omega : 4 < ((4900000-2*e)+30)) (by omega) (by linarith [sqrt_nonneg d])

end Sketch
end BGT.Gap.Power.Rotations
