/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Exceptional

/-! Dimension and commutator bounds for the simultaneous exceptional space. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 1200000
variable {t i h d : ℕ}

theorem capture_dim (big : 600001 ≤ t) (large : t^218898 ≤ d) :
    3*t^190650 ≤ d := by
  have p : 0 < t := by omega
  exact (Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans
    ((pow_succ' t 190650).symm.le.trans ((Nat.pow_le_pow_right p (by decide)).trans large))

theorem capture_cost (big : 600001 ≤ t) (dim : d ≤ t^300000) (st : h ≤ 2) :
    (d:ℝ)^2 * (((tower t 109090)⁻¹)⁻¹*(tower t 109080*(scalarTrack t i h*tower t 109190))) ≤
      (strong big).τ i-4*scalarTrack t i h := by
  let B := tower t 109265
  let a := scalarTrack t i h
  have bp : 1 ≤ B := tower_one _ _
  have b : 0 < B := tower_pos _ _
  have p : 0 ≤ a := (stage_δ big i).le.trans (track_base big i h)
  have c : 20*B^6*a ≤ (strong big).τ i :=
    (stepError_hold (le_trans (by norm_num) (tower_big big 109265 (by decide)))
      (stage_δ big i).le (stage_limit big i) st).2
  rw [inv_inv,le_sub_iff_add_le]
  calc
    _ ≤ B^2 * (B*(B*(a*B))) + 4*a := by
      have p₁ := tower_pos t 109080
      have p₂ := tower_pos t 109190
      have p₃ := tower_pos t 109090
      change _ + 4*a ≤ _
      gcongr
      · exact strong_dim big dim 109265 (by decide)
      all_goals exact tower_mono big (by decide)
    _ = (B^5 + 4)*a := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (by
      linarith only [one_le_pow₀ bp (n := 5),pow_le_pow_right₀ bp (by decide : 5 ≤ 6)]) p) c

theorem capture_small (big : 600001 ≤ t) (dim : d ≤ t^300000) :
    tower t 109080*((d:ℝ)*(tower t 109090)⁻¹) ≤ ((tower t 109070)⁻¹)^2/4 := by
  let B := tower t 109080
  have bp : 0 < B := tower_pos _ _
  have c : 4 ≤ B := le_trans (by norm_num) (tower_big big 109080 (by decide))
  have d' : (d:ℝ) ≤ B := strong_dim big dim 109080 (by decide)
  have a : tower t 109070 ≤ B := tower_mono big (by decide)
  rw [inv_pow,← mul_assoc,← div_eq_mul_inv,← one_div,div_div,
    div_le_div_iff₀ (tower_pos _ _) (mul_pos (pow_pos (tower_pos _ _) _) (by norm_num)),one_mul]
  have p := tower_pos t 109070
  calc
    _ ≤ B*B*(B^2*B) := by gcongr
    _ = B^5 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

theorem capture_large (big : 600001 ≤ t) (dim : d ≤ t^300000) :
    (d:ℝ) < tower t 109080*(((tower t 109070)⁻¹)^2/4) := by
  let B := tower t 109070
  have bp : 0 < B := tower_pos _ _
  have c : 4 < B := lt_of_lt_of_le (by norm_num) (tower_big big 109070 (by decide))
  have d' : (d:ℝ) ≤ B := strong_dim big dim 109070 (by decide)
  rw [inv_pow,← one_div,div_div,← mul_div_assoc,mul_one,
    lt_div_iff₀ (mul_pos (pow_pos bp _) (by norm_num))]
  calc
    _ ≤ B*(B^2*4) := by gcongr
    _ < B*(B^2*B) := by gcongr
    _ = B^4 := by ring
    _ ≤ _ := tower_raise big (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
