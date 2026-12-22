/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceTowers
public import PowerGap.SlicePlane

/-! Accuracy budgets for one common subspace of small codimension. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} {law : Law E}
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
theorem slice_smoothing_charge (big : 6000001 ≤ t) {d : ℕ} (dim : d ≤ t^3000001) :
    3*(13*(tower t 852710)⁻¹) ≤ (tower t 844185)⁻¹ ∧
    4*(d:ℝ) < (↑(2^(t^844195):ℕ):ℝ)*((tower t 844185)⁻¹)^2 ∧
    (d:ℝ)*(tower t 12)⁻¹ ≤ 1/4 ∧
    cutError d (tower t 12)⁻¹ (tower t 844185)⁻¹ ≤ (tower t 844180)⁻¹ ∧
    (tower t 844185)⁻¹*((tower t 12)⁻¹)⁻¹*((tower t 12)⁻¹)⁻¹ ≤ (tower t 844180)⁻¹ := by
  have a := strong_dim big dim 6 (by decide)
  have p : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have b : 5*(d:ℝ) ≤ tower t 8 := tower_times big (tower_up big 6 (by decide)
    (by norm_num)) a (by decide) (by decide) p
  have e : (4:ℝ)*d ≤ tower t 8 := by linarith only [b,p]
  have g : (d:ℝ)^2*2 ≤ tower t 10 :=
    tower_times big (tower_steps big a (by decide : 6 < 8) (by omega) p)
      (tower_up big 6 (by decide) (by norm_num)) (by decide) (by decide) (by norm_num)
  unfold cutError
  rw [Nat.cast_pow,Nat.cast_ofNat,inv_inv]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [← mul_assoc,pow_one,mul_one] using
      slice_tower (f:=844185) (g:=852710) (k:=1) big
        (tower_up big _ (by decide) (by norm_num : (3:ℝ)*13 ≤ 80000))
        (tower_one _ _) zero_le_one (by decide) (by decide) (by omega)
  · rw [inv_pow,← div_eq_mul_inv,lt_div_iff₀ (pow_pos (tower_pos _ _) _)]
    refine lt_of_le_of_lt (tower_times big e
      (tower_raise big (by decide : 844185 < 844186) (by omega))
      (by decide : 8 < 844187) (by decide) (pow_nonneg (tower_pos _ _).le _)) ?_
    exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
      (Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 844187 < 844195))
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (tower_pos _ _) (by norm_num : (0:ℝ) < 4),
      one_mul,mul_comm]
    exact e.trans (tower_mono big (by decide))
  · have c := slice_tower (g:=844185) (f:=844180) (k:=1) big
      (g.trans (tower_mono big (by decide : 10 ≤ 12))) (le_refl (tower t 12))
      (tower_pos _ _).le (by decide) (by decide) (by omega)
    rw [pow_one] at c
    convert c using 1
    ring
  rw [mul_comm ((tower t 844185)⁻¹)]
  simpa only [pow_one] using
    slice_tower (g:=844185) (f:=844180) (k:=1) big
      (le_refl (tower t 12)) (le_refl (tower t 12)) (tower_pos _ _).le
      (by decide) (by decide) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
