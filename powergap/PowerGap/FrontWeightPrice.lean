/- Growth project. 26 December 2026. Apache-2.0. -/
module
public import PowerGap.FrontDrawAbsorb

/-! The coefficient costs of the polynomial tests are negligible on the comparison scale. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations

open Finset Module Real
open scoped Pointwise RealInnerProductSpace
namespace Front

open Sketch
set_option exponentiation.threshold 4000000000

variable {t d u n k m j l : ℕ} {a b δ ε : ℝ}


theorem weight_price (big : 120000000 ≤ t) (dim : d ≤ t^58260000) :
    4*(d:ℝ)^6 ≤ tower t 8 ∧ weightCost d (t^4) ≤ tower t 8 ∧
    weightBound d (t^4) ≤ tower t 8 ∧ 4*(d:ℝ) ≤ 100^(t^4) ∧ 4+2*t^4 ≤ t^10 := by
  have h : 6000001 ≤ t := by omega
  have c := dim_ceiling big dim
  let b := tower t 7
  have large : 10000 ≤ tower t 3 := le_trans (by norm_num) (tower_big h _ (by decide))
  have a : 4 ≤ tower t 3 := le_trans (by norm_num) large
  have u : tower t 3 ≤ b := tower_mono h (by decide)
  have e := a.trans u
  have r := c.trans u
  have f : 0 ≤ b := (tower_pos _ _).le
  have y : (tower t 3)^(t^4) = b := by
    unfold b tower
    rw [← pow_mul,← pow_add]
  have v := (pow_le_pow_left₀ (by norm_num) large (t^4)).trans_eq y
  have g := (pow_le_pow_left₀ (by positivity) c (t^4)).trans_eq y
  have funs : ∀ m : ℕ, m ≤ 16 → b^m ≤ tower t 8 :=
    fun m l => tower_raise h (by decide) (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine le_trans ?_ (funs 7 (by decide))
    rw [pow_succ' b 6]
    gcongr
  · rw [weightCost,mul_comm 6,pow_mul]
    refine (mul_le_mul v (mul_le_mul (mul_le_mul e (pow_le_pow_left₀ (by positivity) r 6)
      (by positivity) f) (mul_le_mul r (pow_le_pow_left₀ (by positivity) g 6) (by positivity) f)
      (by positivity) (by positivity)) (by positivity) f).trans ?_
    exact le_trans (by ring_nf;exact le_rfl) (funs 15 (by decide))
  · unfold weightBound
    exact (mul_le_mul v (mul_le_mul e r (by positivity) f) (by positivity) f).trans
      ((by ring_nf;exact le_rfl : b*(b*b) ≤ b^3).trans (funs 3 (by decide)))
  · refine (mul_le_mul a c (by positivity) (tower_pos _ _).le).trans ?_
    rw [← sq]
    exact (tower_raise h (by decide : 3 < 4) (by omega)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 100) _)
  · have j := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 5 ≤ 10)
    have l : 4 ≤ t^4 := (by omega : 4 ≤ t).trans (Nat.le_self_pow (by decide) _)
    rw [pow_succ' t 4] at j
    exact le_trans (by omega : _ ≤ 3*t^4) ((Nat.mul_le_mul_right _ (by omega : 3 ≤ t)).trans j)

end Front
end BGT.Gap.Power.Rotations
