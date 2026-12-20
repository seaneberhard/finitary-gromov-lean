/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CellRefinement
public import PowerGap.NetPlateau

/-! Elementary sizes for the displacement argument. The number of digits times the logarithm of their range exceeds the original packing cap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t i j h q k e : ℕ} {r x y d : ℝ}

def digitRank (t e : ℕ) : ℕ := t^(2*e-10)
def digitBase (t e : ℕ) : ℕ := 2^(t^((4900000-2*e)+21))

theorem digit_overflow (big : 6000001 ≤ t) (u : 1899995 ≤ e) (v : e ≤ 3000001) :
    2^(t^4900004) < digitBase t e ^ digitRank t e := by
  rw [digitBase,digitRank,← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by omega : 1 < t) (by omega))

theorem radix_product (big : 6000001 ≤ t) {a b c : ℕ} (p : a < c) (q : b < c) :
    tower t a * tower t b ≤ tower t c := by
  unfold tower
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (power_add (by omega) p q)

theorem digit_count (big : 6000001 ≤ t) (v : e ≤ 3000001) :
    (↑(digitRank t e * digitBase t e):ℝ) ≤ tower t ((4900000-2*e)+22) := by
  rw [digitRank,digitBase,Nat.cast_mul,Nat.cast_pow (2:ℕ),Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right (polynomial_le_tower big (by omega) 3 (by decide))
    (by positivity)).trans (radix_product big (by omega) (by omega : ((4900000-2*e)+21) < ((4900000-2*e)+22)))

theorem digit_dimensions (big : 6000001 ≤ t) {d k : ℕ}
    (scale : BlockScale t d e) (rk : k ≤ t^(splitSize t d)) :
    4*k+8+8*t^(e-2) ≤ d ∧ 2*digitRank t e ≤ (t^(e-2))^2 := by
  have tp : 0 < t := by omega
  have a := scale.lo
  have b := scale.remaining
  have z : 1 ≤ t^(e-2) := one_le_pow₀ (by omega)
  have m := rk.trans (Nat.pow_le_pow_right tp (by omega : (splitSize t d) ≤ (e-2)))
  constructor
  · refine le_trans (by omega : 4*k+8+8*t^(e-2) ≤ 20*t^(e-2)) ?_
    refine (Nat.mul_le_mul_right _ (by omega : 20 ≤ t)).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right tp (by omega)).trans scale.lower
  rw [← pow_mul,digitRank]
  refine (Nat.mul_le_mul_right _ (by omega : 2 ≤ t)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right tp (by omega)

theorem digit_precision (big : 6000001 ≤ t) (p : 0 ≤ d) (dim : d ≤ power t 3000001) :
    d^8 * (tower t 1164810)⁻¹ ≤ ((tower t 5)⁻¹)^2 := by
  have v : d ≤ tower t 4 := dim.trans (polynomial_le_tower big (by decide) 4 (by decide))
  rw [← div_eq_mul_inv,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _)
    (pow_pos (tower_pos _ _) _),one_mul]
  exact (mul_le_mul (pow_le_pow_left₀ p v 8) le_rfl (pow_nonneg (tower_pos _ _).le _) (pow_nonneg (tower_pos _ _).le _)).trans
    ((mul_le_mul (tower_raise big (by decide : 4 < 6) (by omega))
      (tower_raise big (by decide : 5 < 6) (by omega)) (pow_nonneg (tower_pos _ _).le _) (tower_pos _ _).le).trans
      (radix_product big (by decide) (by decide)))

end Sketch
end BGT.Gap.Power.Rotations
