/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramClose

/-! Exponential accuracy survives summing over all orders, including the untested tail. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace CutGram

variable {I : Type} [Fintype I] [DecidableEq I] {i : I} {S B : Finset I}
  {β ε u v : ℝ} {H : ℕ} {f g : Finset I → ℝ}

set_option exponentiation.threshold 1200000
variable {t d j k l m a : ℕ}

theorem absorb_exp (p : 0 ≤ β) (k : ℕ) (cost : (j:ℝ)*β ≤ k) :
    (2*(2*β)+1)^j ≤ ((2:ℝ)^k)^8 := by
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (2*(2*β))) j).trans ?_
  rw [← Real.exp_nat_mul]
  have m : (j:ℝ)*(2*(2*β)) ≤ ((k*4:ℕ):ℝ)*1 := by push_cast; linarith only [cost]
  refine (Real.exp_le_exp.mpr m).trans ?_
  rw [Real.exp_nat_mul]
  have a : Real.exp 1 ≤ 2^2 := by
    have w := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at w
    rw [show (1:ℝ) = (2:ℕ)*(1/2:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (w.trans (by norm_num)) _
  refine (pow_le_pow_left₀ (Real.exp_pos _).le a (k*4)).trans ?_
  rw [← pow_mul,← pow_mul,show 2*(k*4) = k*8 by ring]

omit [DecidableEq I] in
theorem aggregate_tail (big : 600001 ≤ t) (dim : d ≤ t^300000)
    (p : 0 ≤ β) (cost : (Fintype.card I:ℝ)*β ≤ power t 14998) :
    (d:ℝ)*weight (2*β) (dust (I := I) (t^14999)) ≤ (power t 530)⁻¹ := by
  rw [weight_dust,← mul_assoc,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (by positivity) (power_pos big _),one_mul]
  have f := absorb_exp p (t^14998) cost
  have e : power t 530 ≤ tower t 14998 :=
    strong_dim big (Nat.pow_le_pow_right (by omega) (by decide)) _ (by decide)
  have w := strong_dim big dim 14998 (by decide)
  refine (mul_le_mul (mul_le_mul w f (by positivity) (tower_pos _ _).le)
    e (power_pos big _).le (mul_nonneg (tower_pos _ _).le (pow_nonneg (tower_pos _ _).le 8))).trans ?_
  change tower t 14998 * (tower t 14998)^8 * tower t 14998 ≤ tower t 14999
  rw [← pow_succ',← pow_succ]
  exact tower_raise big (by decide) (by omega)

theorem floor_dust (big : 600001 ≤ t) (dim : d ≤ t^300000) :
    2*(tower t 19000)⁻¹ ≤ ((2:ℝ)^(t^14999))⁻¹ ∧ (d:ℝ)*(2*(tower t 19000)⁻¹) ≤ 1 := by
  have m : 2 ≤ tower t 14999 := (by norm_num : (2:ℝ) ≤ 80000).trans (tower_big big _ (by decide))
  have a : 2*(tower t 19000)⁻¹ ≤ (tower t 14999)⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (tower_pos _ _) (tower_pos _ _),one_mul]
    exact (mul_le_mul_of_nonneg_right m (tower_pos _ _).le).trans
      ((sq _).symm.le.trans (tower_raise big (by decide) (by omega)))
  exact ⟨a,(mul_le_mul (strong_dim big dim 14999 (by decide)) a
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (tower_pos _ _).le)) (tower_pos _ _).le).trans_eq
      (mul_inv_cancel₀ (tower_pos _ _).ne')⟩

end CutGram

end Sketch
end BGT.Gap.Power.Rotations
