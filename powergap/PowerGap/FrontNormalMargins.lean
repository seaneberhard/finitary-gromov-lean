/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontInverseSpan

/-! Numerical margins for the fixed-radius and thin-image arguments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem six_tiny (big : 120000000 ≤ t) (le : tower t 22830000 ≤ (n:ℝ))
    (h : j ≤ 22830000) :
    ((n:ℝ)^6)⁻¹ ≤ (tower t j)⁻¹ :=
  inv_anti₀ (tower_pos _ _) (((tower_mono (by omega) h).trans le).trans
    (le_self_pow₀ ((tower_one _ _).trans le) (by decide)))

theorem normal_margin (big : 120000000 ≤ t) (le : tower t 22830000 ≤ (m:ℝ))
    (low : n ≤ heightN t 22708000) :
    16*(tower t 22720000)⁻¹ ≤ ((tower t 22718000)⁻¹)^2 ∧
    32*(tower t 22720000)⁻¹ ≤ (tower t 22716000)⁻¹ ∧
    (n:ℝ)*(((m:ℝ)^6)⁻¹*2+2*(tower t 22718000)⁻¹) ≤ (tower t 22716000)⁻¹ ∧
    (n:ℝ)*(tower t 22718000)⁻¹ ≤ (tower t 22716000)⁻¹ := by
  have h := inv_count big low (by decide) (by decide : 22708000 < 22716000)
    (by decide : 22716000 < 22718000) (by norm_num : (4:ℝ) ≤ 80000)
  have u := mul_le_mul_of_nonneg_left (six_tiny big le (by decide : 22718000 ≤ 22830000))
    (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨inv_gap big (by decide) ((by norm_num : (16:ℝ) ≤ 80000).trans
    (tower_big (by omega) _ (by decide))) (by omega),inv_const big (by decide) (by decide)
      (by norm_num),?_,?_⟩
  · linarith only [u,h]
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (inv_nonneg.mpr (tower_pos t 22718000).le)]

theorem normal_residual (big : 120000000 ≤ t) (le : tower t 22830000 ≤ (m:ℝ))
    (low : n ≤ heightN t 22706000) :
    (n:ℝ)*(((m:ℝ)^6)⁻¹ + 2*(tower t 22708000)⁻¹) ≤ 1/100000 := by
  have h := inv_count big low (by decide) (by decide : 22706000 < 22707000)
    (by decide : 22707000 < 22708000) (by norm_num : (6:ℝ) ≤ 80000)
  have u := mul_le_mul_of_nonneg_left (six_tiny big le (by decide : 22708000 ≤ 22830000))
    (Nat.cast_nonneg (α:=ℝ) n)
  have v := inv_anti₀ (by norm_num : (0:ℝ) < 80000)
    (tower_big (by omega : 6000001 ≤ t) 22707000 (by decide))
  linarith only [u,h,v]

end Front
end BGT.Gap.Power.Rotations
