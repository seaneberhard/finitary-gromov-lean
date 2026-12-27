/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontTurnDepth

/-! Quantifying the fourth-root losses in the reverse iteration. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem turn_price (big : 120000000 ≤ t) (r : k ≤ t^8) :
    (tower t 22722000)^2*((tower t 22722000)^2)^k ≤ tower t 22724000 := by
  have p : 0 < t := by omega
  have h : 0 < t^8 := by positivity
  have g : 2*(1+k) ≤ t^9 := by
    rw [pow_succ' t 8]
    exact le_trans (by omega : 2*(1+k) ≤ 4*t^8) (Nat.mul_le_mul_right _ (by omega))
  rw [← pow_succ',← pow_mul]
  rw [add_comm 1 k] at g
  unfold tower
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ g).trans
    ((pow_add t 22722000 9).symm.le.trans (Nat.pow_le_pow_right p (by decide))))

theorem turn_root (h : 1 ≤ a) (q : 0 < b) (p : 0 ≤ δ) (n : 0 < k)
    (e : (δ/a)^k ≤ a*(a*b⁻¹)) (c : a^2*(a^2)^k ≤ b) : δ ≤ a⁻¹ := by
  have i : 0 < a := by linarith only [h]
  have l : a*(a*b⁻¹) ≤ ((a^2)⁻¹)^k := by
    rw [← mul_assoc,← sq,inv_pow,← div_eq_mul_inv,← one_div,
      div_le_div_iff₀ q (by positivity),one_mul]
    exact c
  have u := (pow_le_pow_iff_left₀ (div_nonneg p i.le) (by positivity) n.ne').mp (e.trans l)
  rwa [sq,mul_inv,← div_eq_mul_inv,div_le_div_iff_of_pos_right i] at u

end Front
end BGT.Gap.Power.Rotations
