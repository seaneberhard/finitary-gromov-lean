/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontBandProducts

/-! Uniform allowances for the local transfer through the full product length. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


def BandPlan.FitsCell (P : BandPlan d n) (t : ℕ) :=
  P.span ≤ heightN t 22700000 ∧ P.c ≤ 1/10^24 ∧
  P.η ≤ 1/10^12 ∧ 8*(tower t 22704000)⁻¹ ≤ P.η ∧ 10+P.η/2 ≤ 2^P.v*(P.η/2)

theorem BandPlan.span_pos (P : BandPlan d n) : 1 ≤ P.span := by
  have := P.hp
  exact pow_pos (mul_pos (by positivity) this) _

theorem cell_total_length (big : 120000000 ≤ t)
    (l : k ≤ heightN t 22700000) :
    k * (heightN t 22700000+heightN t 22700000) ≤ heightN t 22702000 := by
  have a := height_factor big (le_refl (heightN t 22700000)) (by decide)
    (by decide : 22700000 < 22701000) (by decide : 2 ≤ 80000)
  rw [← two_mul]
  refine (Nat.mul_le_mul (l.trans (height_le big (by decide : 22700000 ≤ 22701000))) a).trans ?_
  rw [← sq]
  exact height_raise big (by decide) (by omega)

theorem cell_correction (big : 120000000 ≤ t) (dim : d ≤ t^58260000)
    (l : k ≤ heightN t 22700000) :
    (d:ℝ)^2 * ((k:ℝ)*(2*(tower t 22712000)⁻¹)) ≤ (tower t 22704000)⁻¹ := by
  have a := inv_count big l (by decide) (by decide : 22700000 < 22708000)
    (by decide : 22708000 < 22712000) (by norm_num : (2:ℝ) ≤ 80000)
  rw [mul_comm 2 (k:ℝ),mul_assoc] at a
  refine (mul_le_mul_of_nonneg_left a (sq_nonneg (d:ℝ))).trans ?_
  refine inv_fee big (by decide) ?_
  simpa only [one_mul] using dim_fee big dim (by decide : 3 < 22704000)
    (by norm_num : (1:ℝ) ≤ 80000) (by omega : 2+1 ≤ t)

end Front
end BGT.Gap.Power.Rotations
