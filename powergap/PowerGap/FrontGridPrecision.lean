/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontGridSpan

/-! Resolution checks for block correction and the local four-dimensional count. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem grid_precision (big : 120000000 ≤ t) (s : ProbeSpace t) :
    ((4:ℝ)^t*(2*gridTheta t))^2 ≤ 1/10^52/2 := by
  have h : (4:ℝ)^t ≤ tower t 22670000 := by
    rw [← height_cast]
    exact_mod_cast grid_shrink big
  have a := inv_fee big (by decide : 22670000 < 22675000) h
  have b := grid_macro big s (by decide : 3 ≤ 22670000)
  unfold gridTheta
  rw [mul_left_comm]
  refine (pow_le_pow_left₀ (by have := tower_pos t 22675000; positivity)
    (mul_le_mul_of_nonneg_left (a.trans b) (by norm_num : (0:ℝ) ≤ 2)) 2).trans ?_
  norm_num

theorem grid_fit (big : 120000000 ≤ t) (s : ProbeSpace t) :
    gridTheta t ≤ 1/10^12 ∧ 8*(tower t 22704000)⁻¹ ≤ gridTheta t ∧
      10+gridTheta t/2 ≤ 2^(t^22680000)*(gridTheta t/2) := by
  have z := grid_macro big s (by decide : 3 ≤ 22675000)
  refine ⟨z.trans (by norm_num),inv_const big (by decide) (by decide) (by norm_num),?_⟩
  have b := inv_const big (by decide : 22675000 < 22680000) (by decide)
    (by norm_num : (21:ℝ) ≤ 80000)
  have p : 21 ≤ tower t 22680000 * gridTheta t := by
    rw [← div_eq_mul_inv,div_le_iff₀ (tower_pos _ _),mul_comm] at b
    exact b
  change 10+(tower t 22675000)⁻¹/2 ≤ tower t 22680000*((tower t 22675000)⁻¹/2)
  unfold gridTheta at p
  linarith only [p,z]

end Front
end BGT.Gap.Power.Rotations
