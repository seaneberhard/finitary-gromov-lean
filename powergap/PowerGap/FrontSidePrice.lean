/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontSideLaw

/-! Spending the precision of the first average on a spectral gap. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}

variable {x y z w A U D H G i r p q : ℕ}


theorem side_accuracy (big : 120000000 ≤ t) :
    2*sideErr t+(1+sideErr t)*(2*sideErr t)+2*sideErr t ≤ 8*sideErr t := by
  have a : sideErr t ≤ 1 :=
    inv_le_one_of_one_le₀ (le_trans (by norm_num) (tower_big (by omega : 6000001 ≤ t) _ (by decide)))
  have b : 0 ≤ sideErr t := inv_nonneg.mpr (tower_pos _ _).le
  linarith only [mul_le_mul_of_nonneg_right a b]

theorem side_price (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    (d:ℝ)*(tower t 20000)⁻¹ ≤ 1/4 ∧
    (d:ℝ)^2*(((tower t 20000)⁻¹)⁻¹*(8*sideErr t)) ≤ (tower t 10000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  have b : 4*(d:ℝ) ≤ tower t 20000 := by
    simpa using dim_fee big dim (by decide : 3 < 20000)
      (by norm_num : (4:ℝ) ≤ 80000) (by omega : 1+1 ≤ t)
  have u := dim_fee big dim (by decide : 3 < 20000)
    (by norm_num : (8:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num)]
    linarith only [b]
  rw [inv_inv,show (d:ℝ)^2*(tower t 20000*(8*sideErr t))=
    (8*(d:ℝ)^2)*(tower t 20000*sideErr t) by ring]
  refine le_trans ?_ (inv_step big (by decide : 10000 ≤ 20000))
  unfold sideErr
  rw [← mul_assoc]
  have k := mul_le_mul_of_nonneg_right u (tower_pos t 20000).le
  rw [← sq] at k
  exact (mul_le_mul_of_nonneg_right k (inv_pos.mpr (tower_pos t 40000)).le).trans
    (by rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),
             one_mul,← pow_succ]
        exact tower_raise h (by decide) (by omega))

end Front
end BGT.Gap.Power.Rotations
