/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontWordWindow

/-! Enough room to compare every product of up to t to the tenth power entries. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


def travelCost (t : ℕ) :=
  let e := (tower t 22714000)⁻¹
  2*e+(1+e)*((t^10:ℕ)*e)+2*e

theorem travel_small {c : ℝ} (big : 80000 ≤ a) (low : a^3 ≤ b) (upper : b ≤ c)
    (small : (n:ℝ) ≤ a) :
    4*(2*b⁻¹+(1+b⁻¹)*((n:ℝ)*b⁻¹)+2*b⁻¹)+c⁻¹ ≤ a⁻¹ := by
  have ap : 1 ≤ a := by linarith only [big]
  have bp := (one_le_pow₀ ap).trans low
  have p : 0 < a := by linarith only [ap]
  have q : 0 < b := by linarith only [bp]
  have e := inv_le_one_of_one_le₀ bp
  have r := inv_anti₀ q upper
  calc
    _ ≤ (17+8*(n:ℝ))*b⁻¹ := by
      linarith only [r,mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (n:ℝ)*b⁻¹)]
    _ ≤ _ := by
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ q p,one_mul]
      refine le_trans ?_ low
      rw [pow_succ]
      apply mul_le_mul_of_nonneg_right _ p.le
      nlinarith only [big,small]

theorem travel_accuracy (big : 120000000 ≤ t) :
    4*travelCost t+(tower t 22820000)⁻¹ ≤ (tower t 22713000)⁻¹ := by
  have h : 6000001 ≤ t := by omega
  exact travel_small (tower_big h _ (by decide))
    (tower_raise h (by decide) (by omega)) (tower_mono h (by decide))
    (poly_under big (le_refl (t^10)) ((by omega : 10 ≤ t).trans
      (Nat.le_self_pow (by decide) _)) (by decide))

end Front
end BGT.Gap.Power.Rotations
