/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MiddleLetter

/-! A common polynomial tolerance absorbs the design error, the rounding error and the negligible fibres. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y Z U V : Rot E} {D T M : E →L[ℝ] E} {a b c : Finset (Rot E)}
  {δ ε l u v : ℝ}

set_option exponentiation.threshold 1200000

variable [DecidableEq (Rot E)]
  {g : Rot E × Rot E → Rot E} {s : Finset (Rot E × Rot E)} {r : ℝ}

variable {t i h q j k n : ℕ} {big : 600001 ≤ t} {law : Law E} {Q : Submodule ℝ E}
  {A : Type} [Finite A] {S : Finset A} {R : A → Rot E} {J K : E →L[ℝ] E}

theorem score_precision_at {e z : ℕ} (fit : 153100+z < e) (big : 600001 ≤ t) {d r : ℝ}
    (h : power t e ≤ d) (w : r ≤ power t 153100) :
    64*(r+1)*d⁻¹ ≤ invPower t z := by
  have p : 0 < d := (power_pos big _).trans_le h
  rw [invPower,← div_eq_mul_inv,← one_div,div_le_div_iff₀ p (power_pos big _),one_mul]
  have a : 64*(r+1) ≤ 128*power t 153100 := by linarith only [w,power_one big 153100]
  refine (mul_le_mul_of_nonneg_right a (power_pos big _).le).trans ?_
  rw [mul_assoc,power_mul]
  exact (power_gain big fit (by norm_num)).trans h

theorem score_precision (big : 600001 ≤ t) {d r : ℝ}
    (h : power t 235000 ≤ d) (w : r ≤ power t 153100) :
    64*(r+1)*d⁻¹ ≤ invPower t 81000 :=
  score_precision_at (by decide) big h w

theorem resolution_cost (big : 600001 ≤ t) (j : ℕ) :
    power t 300000*resolution t (j+1) ≤ invPower t 153100 := by
  have a : resolution t (j+1) ≤ (tower t 4)⁻¹ :=
    (inv_le_inv₀ (pow_pos (tower_pos _ _) _) (tower_pos _ _)).mpr
      (le_self_pow₀ (tower_one _ _) (by omega))
  refine (mul_le_mul_of_nonneg_left a (power_pos big _).le).trans ?_
  rw [invPower,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (tower_pos _ _) (power_pos big _),one_mul,power_mul]
  exact polynomial_le_tower big (by decide) _ (by decide)

omit [FiniteDimensional ℝ E] [DecidableEq (Rot E)] in
theorem score_resolution (big : 600001 ≤ t) (j : ℕ) (dim : finrank ℝ E ≤ t^300000) :
    √(dR E)*resolution t (j+1) ≤ invPower t 153100 := by
  have h : dR E ≤ power t 300000 := by unfold dR power; exact_mod_cast dim
  have l : √(dR E) ≤ power t 300000 := by
    apply le_of_sq_le_sq _ (power_pos big _).le
    rw [Real.sq_sqrt (dR_nonneg _)]
    exact h.trans (le_self_pow₀ (power_one big _) (by decide))
  exact (mul_le_mul_of_nonneg_right l (dyadic_pos _ _).le).trans (resolution_cost big j)

theorem ascent_pay (big : 600001 ≤ t) (k : ℕ) :
    10*((2^(2*k) : ℕ):ℝ)/((2^(2*k+t^4) : ℕ):ℝ) ≤ 10*invPower t 153100 := by
  rw [pow_add,Nat.cast_mul,div_mul_eq_div_div, mul_div_cancel_right₀ _
    (by positivity : ((2^(2*k) : ℕ):ℝ) ≠ 0),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (inv_le_inv₀ (tower_pos t 4) (power_pos big _)).mpr
    (polynomial_le_tower big (by decide) 4 (by decide))

end Sketch
end BGT.Gap.Power.Rotations
