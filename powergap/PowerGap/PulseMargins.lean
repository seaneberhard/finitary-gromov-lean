/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PulseConstants

/-! There is room at both ends of the interval of displacements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t e i j k q d w m n : ℕ} {x y : ℝ}


theorem tower_margin (big : 6000001 ≤ t) {a b c : ℕ} (x₀ : x ≤ tower t a)
    (u : a < c) (v : b+1 < c) (q : k ≤ t) :
    x * (tower t c)⁻¹ ≤ ((tower t b)⁻¹)^k := by
  rw [← div_eq_mul_inv,inv_pow,← one_div,div_le_div_iff₀ (tower_pos _ _)
    (pow_pos (tower_pos _ _) _),one_mul]
  exact tower_times big x₀ (tower_raise big (by omega : b < b+1) q) u v
    (pow_nonneg (tower_pos _ _).le _)

theorem pulse_digits (big : 6000001 ≤ t) (a : 1899995 ≤ e) (v : e ≤ 3000001) :
    (4*((digitRank t e * digitBase t e:ℕ):ℝ)^2)^2 * (tower t 1100202)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),one_mul]
  have u := tower_steps big (digit_count big v) (by omega : (4900000-2*e)+22 < 1100192)
    (by omega : 2 ≤ t) (Nat.cast_nonneg _)
  have y := tower_times big (tower_up big 3 (by decide) (by norm_num : (4:ℝ) ≤ 80000)) u
    (by decide : 3 < 1100193) (by decide) (sq_nonneg _)
  exact tower_steps big y (by decide) (by omega) (by positivity)

theorem pulse_parameters (big : 6000001 ≤ t) (dim : d ≤ t^3000001) :
    2*(tower t 1164910)⁻¹ ≤ ((tower t 1164660)⁻¹)^6 ∧
    8*(d:ℝ)^6*(tower t 1164810)⁻¹ ≤ ((tower t 1164660)⁻¹)^6 ∧
    (d:ℝ)^8*(tower t 1164810)⁻¹ ≤ ((tower t 1164660)⁻¹)^3 := by
  have g := strong_dim big dim 3 (by decide)
  have u := tower_times big (tower_up big 3 (by decide) (by norm_num : (8:ℝ) ≤ 80000))
    (tower_steps big g (by decide : 3 < 4) (by omega : 6 ≤ t) (by positivity))
    (by decide : 3 < 5) (by decide) (by positivity)
  exact ⟨tower_margin big (tower_up big 3 (by decide) (by norm_num)) (by decide)
      (by decide) (by omega),tower_margin big u (by decide) (by decide) (by omega),
    tower_margin big (tower_steps big g (by decide : 3 < 4) (by omega) (by positivity))
      (by decide) (by decide) (by omega)⟩

end Sketch
end BGT.Gap.Power.Rotations
