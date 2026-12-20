/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TraceCost

/-! The projected variance allows a spectral cut of rank at most the dimension divided by t to power 511. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000

variable {t d r : ℕ}

theorem fitted_scale (big : 6000001 ≤ t) (x : ℝ) :
    (x * power t 3000001 * (power t 3000521)⁻¹) * power t 520 = x := by
  rw [mul_assoc x,← div_eq_mul_inv, mul_assoc,div_mul_eq_mul_div,power_mul,
    div_self (power_pos big 3000521).ne',mul_one]

theorem combined_fitted_scale (big : 6000001 ≤ t) {x y : ℝ} {u : ℕ}
    (rank : power t (u+570) ≤ x) (fit : y*power t 520 ≤ x) :
    (2*power t (u+50) + 2*y)*power t 519 ≤ x := by
  have a := (power_gain big (by omega : (u+50)+519 < (u+570))
    (by norm_num : (4:ℝ) ≤ 6000001)).trans rank
  rw [← power_mul] at a
  have b := power_gain big (by decide : 519 < 520)
    (by norm_num : (4:ℝ) ≤ 6000001)
  by_cases h : 0 ≤ y
  · linarith only [a,fit,mul_le_mul_of_nonneg_left b h]
  linarith only [a,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (power_pos big 519).le,
    (power_pos big _).le.trans rank]

open ContinuousLinearMap TensorProduct
variable {X L E : Type} [Finite L] [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq (Rot E)] {s : Finset L} {U : L → Rot E}
  {J K : E →L[ℝ] E} {i h : ℕ} {big : 6000001 ≤ t}
  {v : X → E} {Y : E ⊗[ℝ] E}

theorem sampled_fitted (a : Ready big i h s U J K) (norm : ∑ x, ‖v x‖^2 = 1)
    (flat : (finrank ℝ E : ℝ)*‖mat (raw v)‖ ≤ 10)
    (fixed : moves (relatives s U) id v (blockTrack t i h*tower t 1164960))
    (near : ‖Y-raw v‖^2 ≤
      (power t 3000521)⁻¹ * samplingScale (power t 3000001) (finrank ℝ E)) :
    ‖vec (defect Y)‖^2 * power t 519 ≤ (finrank ℝ E:ℝ) := by
  let d : ℝ := finrank ℝ E
  have dp : 0 ≤ d := Nat.cast_nonneg _
  have e : vec (defect Y) = vec (defect (raw v)) + d • (raw v-Y) := by
    simp only [defect,vec_sub,vec_smul,vec_mat,d,smul_sub]
    abel
  have h : power t ((splitSize t (finrank ℝ E))+570) ≤ (finrank ℝ E : ℝ) :=
    Nat.cast_le.mpr (split_power big a.rank (by omega))
  have b : ‖d • (raw v-Y)‖^2 * power t 520 ≤ d := by
    rw [norm_smul,Real.norm_of_nonneg dp,mul_pow,norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (scale_cancel ((power_pos big _).trans_le h) near)
      (power_pos big _).le).trans_eq (fitted_scale big d)
  rw [e]
  exact (mul_le_mul_of_nonneg_right ((norm_pair_sq _ _).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (defect_fit a norm flat fixed) (by norm_num : (0:ℝ) ≤ 2)) _))
    (power_pos big _).le).trans (combined_fitted_scale big h b)

theorem fitted_rank (big : 6000001 ≤ t) {p q : ℕ}
    (rank : t^1899996 ≤ d) (cost : p*t^511 ≤ d) (w : q ≤ t^(splitSize t d)) :
    (p+2*q)*t^508 ≤ d := by
  have a : p*t^509 ≤ d :=
    (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega : 0 < t)
      (by decide : 509 ≤ 511))).trans cost
  have b : q*t^509 ≤ d := by
    refine (Nat.mul_le_mul_right _ w).trans ?_
    rw [← pow_add]
    exact split_power big rank (by omega)
  rw [pow_succ,← mul_assoc] at a b
  have u := (Nat.mul_le_mul_left (p*t^508) (show 3 ≤ t by omega)).trans a
  have v := (Nat.mul_le_mul_left (q*t^508) (show 3 ≤ t by omega)).trans b
  rw [add_mul,mul_assoc]
  omega

end Sketch
end BGT.Gap.Power.Rotations
