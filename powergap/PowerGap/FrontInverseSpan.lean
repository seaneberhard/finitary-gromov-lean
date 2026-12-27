/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontNormalColumns

/-! Elementary bookkeeping with inverse scales and integer lengths. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem inv_step (big : 120000000 ≤ t) (h : j ≤ k) :
    (tower t k)⁻¹ ≤ (tower t j)⁻¹ := inv_anti₀ (tower_pos _ _) (tower_mono (by omega) h)

theorem inv_gap (big : 120000000 ≤ t) (h : j < k) (g : a ≤ tower t j) (v : m+1 ≤ t) :
    a*(tower t k)⁻¹ ≤ ((tower t j)⁻¹)^m := by
  rw [inv_pow,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (pow_pos (tower_pos _ _) _),one_mul]
  exact (mul_le_mul_of_nonneg_right g (pow_nonneg (tower_pos _ _).le _)).trans
    ((pow_succ' _ _).symm.le.trans (tower_raise (by omega) h v))

theorem inv_fee (big : 120000000 ≤ t) (h : j < k) (g : a ≤ tower t j) :
    a*(tower t k)⁻¹ ≤ (tower t j)⁻¹ := by
  simpa only [pow_one] using inv_gap big h g (by omega : 1+1 ≤ t)

theorem inv_const (big : 120000000 ≤ t) (h : j < k) (p : 2 ≤ j) (g : a ≤ 80000) :
    a*(tower t k)⁻¹ ≤ (tower t j)⁻¹ :=
  inv_fee big h (g.trans (tower_big (by omega : 6000001 ≤ t) _ p))

theorem inv_count (big : 120000000 ≤ t) (l : n ≤ heightN t u) (p : 2 ≤ u)
    (r : u < j) (h : j < k) (g : a ≤ 80000) :
    a*(n:ℝ)*(tower t k)⁻¹ ≤ (tower t j)⁻¹ := by
  apply inv_fee big h
  have v : (n:ℝ) ≤ tower t u := by rw [← height_cast];exact_mod_cast l
  refine (mul_le_mul (g.trans (tower_big (by omega : 6000001 ≤ t) _ p)) v (by positivity) (tower_pos _ _).le).trans ?_
  rw [← sq]
  exact tower_raise (by omega) r (by omega)

end Front
end BGT.Gap.Power.Rotations
