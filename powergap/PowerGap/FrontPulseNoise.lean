/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontPulseRank

/-! The precision cost of the fourth moment and the covering balls. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem noise_floor (big : 120000000 ≤ t) {x b : ℝ}
    (s : x ≤ tower t 22724000) (c : tower t 22726000 ≤ b)
    (m : ℕ) (small : m ≤ 6) :
    x*b⁻¹ ≤ ((tower t 22724000)⁻¹)^m := by
  have p := tower_pos t 22724000
  have q := (tower_pos t 22726000).trans_le c
  rw [inv_pow,← div_eq_mul_inv,← one_div,div_le_div_iff₀ q (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right s (pow_nonneg p.le m)).trans
    ((pow_succ' _ m).symm.le.trans ((tower_raise (by omega) (by decide) (by omega)).trans c))

theorem pulse_noise (big : 120000000 ≤ t) (a : RootWindow t u) (dim : d ≤ t^58260000) :
    2*(10*(tower t 22830000)⁻¹) ≤ ((tower t 22724000)⁻¹)^6 ∧
    8*(d:ℝ)^6*(tower u 758469)⁻¹ ≤ ((tower t 22724000)⁻¹)^6 ∧
    (d:ℝ)^8*(tower u 758469)⁻¹ ≤ ((tower t 22724000)⁻¹)^3 := by
  have h : 6000001 ≤ t := by omega
  have b : 8 ≤ tower t 3 := le_trans (by norm_num) (tower_big h _ (by decide))
  have l := (a.precision (by omega)).1
  have g := dim_ceiling big dim
  rw [← mul_assoc]
  refine ⟨noise_floor big ?_ (tower_mono h (by decide)) 6 le_rfl,
    noise_floor big ?_ l 6 le_rfl,noise_floor big ?_ l 3 (by decide)⟩
  · exact le_trans (by norm_num) (tower_big h _ (by decide))
  · exact (mul_le_mul b (pow_le_pow_left₀ (by positivity) g 6)
      (by positivity) (tower_pos _ _).le).trans
      ((pow_succ' _ 6).symm.le.trans (tower_raise h (by decide) (by omega)))
  exact (pow_le_pow_left₀ (by positivity) g 8).trans (tower_raise h (by decide) (by omega))

theorem pulse_size (big : 120000000 ≤ t) :
    (4*((t^101000000*2:ℕ):ℝ)^2)^2 * (tower t 10)⁻¹ ≤ 1 := by
  have h : 6000001 ≤ t := by omega
  have d : t^101000000*2 ≤ t^101000001 := by
    rw [pow_succ t 101000000]
    exact Nat.mul_le_mul_left _ (by omega)
  have k : 101000001 ≤ t^2 := (by omega : 101000001 ≤ t).trans
    (Nat.le_self_pow (by decide) _)
  have p : 4 ≤ tower t 3 := le_trans (by norm_num) (tower_big h _ (by decide))
  have v := poly_under big d k (by decide : 3 ≤ 3)
  rw [← div_eq_mul_inv,div_le_one (tower_pos _ _)]
  have x := (mul_le_mul p (pow_le_pow_left₀ (by positivity) v 2) (by positivity)
    (tower_pos _ _).le).trans_eq (pow_succ' _ 2).symm
  refine (pow_le_pow_left₀ (by positivity) x 2).trans ?_
  rw [← pow_mul]
  exact tower_raise h (by decide) (by omega)

end Front
end BGT.Gap.Power.Rotations
