/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.OrderEntropy

/-! The order cutoff contributes only once to the row degree. All remaining losses are small powers of the base. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate Classical

namespace Spectrum

set_option exponentiation.threshold 25000000
variable {t d e h i j k l m n Q N : ℕ}

theorem degree_price (big : 6000001 ≤ t) (q : Q ≤ t^k) (d h : ℕ) :
    orderDegree (d*t^h) t Q (t^12) ≤ d*t^(h+k+19) := by
  unfold orderDegree
  calc
    _ = d * (2048 * width t * (t^12) * Q * t^h) := by ring
    _ ≤ d * (t * t^5 * t^12 * t^k * t^h) :=
      Nat.mul_le_mul_left d (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (width_le big))) q))
    _ ≤ _ := by
      rw [← pow_succ',← pow_add,← pow_add,← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem arc_sparse (big : 6000001 ≤ t) (high : 4 ≤ k) :
    64*width t*invPower t k^2 ≤ 1 := by
  have e : 64*(width t:ℝ) ≤ power t 6 := by
    unfold power
    rw [pow_succ' t 5]
    exact_mod_cast Nat.mul_le_mul (by omega : 64 ≤ t) (width_le big)
  rw [sq,invPower_mul,invPower,← div_eq_mul_inv,div_le_iff₀ (power_pos big _),one_mul]
  exact e.trans (power_mono big (by omega))

theorem screen_price (big : 6000001 ≤ t) (q : Q ≤ t^1100461) (np : 0 < N) :
    weight N * ((↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*32))) ≤ tower t 3 := by
  have g : (↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*32)) ≤ power t 1100480 := by
    unfold power
    have h : t^12 * (width t * (128*Q*32)) ≤ t^1100480 := by
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (width_le big)
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 128 ≤ t) q) (by omega : 32 ≤ t)))).trans ?_
      rw [← pow_succ' t 1100461,← pow_succ,← pow_add,← pow_add]
    exact_mod_cast h
  exact (mul_le_mul (weight_le np) g (by positivity) (by norm_num)).trans
    ((power_gain big (by decide : 1100480 < 1100481) (by norm_num)).trans
      (polynomial_le_tower big (by decide) 3 (by decide)))

theorem screen_room (big : 6000001 ≤ t) (q : Q ≤ t^1100461) (np : 0 < N)
    (long : 3 < l) (span : l < j) :
    weight N * ((↑(t^12:ℕ):ℝ) * (width t * (((128*Q:ℕ):ℝ)*(32/(tower t j))))) ≤
      (tower t l)⁻¹ := by
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (screen_price big q np) (tower_pos _ _).le).trans
    (radix_product big (long.trans span) span)

theorem large_tower (big : 6000001 ≤ t) (h : 3 ≤ j) : 128 ≤ tower t j := by
  have u : (128:ℝ) ≤ t := by exact_mod_cast (by omega : 128 ≤ t)
  refine u.trans ?_
  simpa only [pow_one] using polynomial_le_tower big (by decide : 1 ≤ 10000000) j h

end Spectrum
end Sketch
end BGT.Gap.Power.Rotations
