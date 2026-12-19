/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TurnLength

/-! A short conjugation preserves the tensor accurately enough for the original sign arrays. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000

variable {t i n h q : ℕ} {big : 600001 ≤ t} {ε : ℝ}
theorem turn_tiny (big : 600001 ≤ t) (hi : i*t^199100 < t^300000) (h₀ : h ≤ 2) :
    scalarTrack t i h*tower t 114200 ≤ (tower t 113940)⁻¹ := by
  let B := tower t 114225
  have bp : 1 ≤ B := tower_one _ _
  have p := (stage_δ big i).le.trans (track_base big i h)
  have a := stepError_hold (le_trans (by norm_num) (tower_big big 114225 (by decide)))
    (stage_δ big i).le (stage_limit big i) h₀
  have b : 20*B^6*scalarTrack t i h ≤ 1 :=
    a.2.trans ((strong big).range _ hi).2.le
  rw [← one_div,le_div_iff₀ (tower_pos _ _),mul_assoc,mul_comm]
  refine (mul_le_mul_of_nonneg_right ?_ p).trans b
  calc
    _ ≤ B*B := mul_le_mul (tower_mono big (by decide)) (tower_mono big (by decide))
      (tower_pos _ _).le (zero_le_one.trans bp)
    _ ≤ B^6 := by rw [← sq]; exact pow_le_pow_right₀ bp (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

theorem turn_short_move (big : 600001 ≤ t) (hi : i*t^199100 < t^300000) (st : h ≤ 2)
    (bound : (q:ℝ)*scalarTrack t i h ≤ (tower t 114180)⁻¹) :
    (2*(q:ℝ)+1)*(scalarTrack t i h*tower t 114150) ≤ (tower t 113940)⁻¹ := by
  have p := turn_positive big i h
  have a := turn_tiny big hi st
  have b : scalarTrack t i h ≤ (tower t 114180)⁻¹ := by
    rw [← one_div,le_div_iff₀ (tower_pos _ _)]
    exact (mul_le_mul_of_nonneg_left (tower_mono big (by decide)) p.le).trans
      (a.trans (inv_le_one_of_one_le₀ (tower_one _ _)))
  have g : (2*(q:ℝ)+1)*scalarTrack t i h ≤ 3*(tower t 114180)⁻¹ := by
    linarith only [b,bound]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right g (tower_pos _ _).le).trans ?_
  rw [mul_right_comm,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
  have e := (by norm_num : (3:ℝ) ≤ 80000).trans (tower_big big 114150 (by decide))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right e (tower_pos _ _).le)
    (tower_mono big (by decide : 113940 ≤ 114150)) (tower_pos _ _).le
    (mul_nonneg (tower_pos _ _).le (tower_pos _ _).le)).trans ?_
  rw [← sq,← pow_succ]
  exact tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
