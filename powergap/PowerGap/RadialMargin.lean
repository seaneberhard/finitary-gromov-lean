/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Transverse

/-! The dimensional margins for the signed Gaussian test. Only the mean squared transverse error and the mean deficit of length enter. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

theorem height_margin (big : 6000001 ≤ t) (dim : t^293598 ≤ finrank ℝ F) :
    (√(dR F))⁻¹*capHeight t < testBias t/16 := by
  have l : power t 146799 ≤ √(dR F) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq,power_mul]
    exact Nat.cast_le.mpr dim
  have r := (power_pos big _).trans_le l
  rw [capHeight,testBias,invPower,inv_mul_lt_iff₀ r,← mul_div_assoc,← div_eq_mul_inv,
    lt_div_iff₀ (by norm_num : (0:ℝ) < 16),lt_div_iff₀ (power_pos big _),mul_right_comm,
    power_mul,mul_comm]
  refine lt_of_lt_of_le ?_ ((power_gain big (by decide : 140370+6425 < 146799)
    (by norm_num : (17:ℝ) ≤ 6000001)).trans l)
  exact mul_lt_mul_of_pos_right (by norm_num) (power_pos big _)

theorem energy_margin (big : 6000001 ≤ t) : invPower t 12880 ≤ (testBias t/32)^2 := by
  rw [testBias,div_pow,sq (invPower t 6425),invPower,invPower,← mul_inv,power_mul,
    le_div_iff₀ (by norm_num : (0:ℝ) < 32^2),mul_comm,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (power_pos big _) (power_pos big _),one_mul]
  exact power_gain big (by decide) (by norm_num)

omit [InnerProductSpace ℝ F] in
theorem energy_length (big : 6000001 ≤ t) {x : F} (e : ‖x‖^2 ≤ invPower t 12880) :
    ‖x‖ ≤ testBias t/32 :=
  le_of_sq_le_sq (e.trans (energy_margin big))
    (div_nonneg (test_bias_pos big).le (by norm_num))

def offAxis (g y : F) := away (radial (√(dR F)) g) y

theorem offAxis_small [FiniteDimensional ℝ F] [Nontrivial F] (g y : F) :
    ‖offAxis g y‖ ≤ ‖y‖ :=
  away_bound (radial_small (Real.sqrt_pos.mpr dR_pos) _) _

theorem offAxis_hit (big : 6000001 ≤ t) (dim : t^293598 ≤ finrank ℝ F)
    (e : ‖x-y‖^2 ≤ invPower t 12880) (z : ‖offAxis g y‖^2 ≤ invPower t 12880) (w : ‖y‖ ≤ 1) :
    ∃ a : ℝ, ‖x-a • g‖ ≤ testBias t/16 ∧ |a| * capHeight t < testBias t/16 := by
  let r := √(dR F)
  have p : 0 < r := by
    apply Real.sqrt_pos.mpr
    exact lt_of_lt_of_le (power_pos big 293598) (Nat.cast_le.mpr dim)
  let a := ⟪y,radial r g⟫*(max r ‖g‖)⁻¹
  refine ⟨a,?_,?_⟩
  · have eq : offAxis g y = y-a • g := by
      unfold a offAxis away radial r
      rw [mul_smul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans ?_
    rw [← eq]
    linarith only [energy_length big e,energy_length big z]
  · have v : |a| ≤ r⁻¹ := by
      unfold a
      rw [abs_mul,abs_of_pos (inv_pos.mpr (radial_pos p g))]
      exact (mul_le_of_le_one_left (inv_pos.mpr (radial_pos p g)).le
        ((inner_estimate _ (radial_small p g)).trans w)).trans
          ((inv_le_inv₀ (radial_pos p g) p).mpr (le_max_left _ _))
    exact (mul_le_mul_of_nonneg_right v (height_pos big).le).trans_lt (height_margin big dim)

end Sketch
end BGT.Gap.Power.Rotations
