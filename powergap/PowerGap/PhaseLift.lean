/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramCode
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Quantitative phase estimates on a single branch of the exponential. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped ComplexConjugate
variable {H k j n : ℕ} {ε x y : ℝ} {z w : ℂ}

def unitPhase (x : ℝ) := Complex.exp (Complex.I * x)

theorem unitPhase_norm (x : ℝ) : ‖unitPhase x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal x

theorem unitPhase_nz (x : ℝ) : unitPhase x ≠ 0 :=
  Complex.exp_ne_zero _

theorem unitPhase_zero : unitPhase 0 = 1 := by simp [unitPhase]

theorem unitPhase_add (x y : ℝ) : unitPhase (x+y) = unitPhase x * unitPhase y := by
  rw [unitPhase,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

theorem unitPhase_sub (x y : ℝ) : unitPhase (x-y) = unitPhase x / unitPhase y := by
  rw [unitPhase,Complex.ofReal_sub,mul_sub,Complex.exp_sub]
  rfl

theorem unitPhase_nat (n : ℕ) (x : ℝ) : unitPhase (n*x) = unitPhase x ^ n := by
  unfold unitPhase
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_left_comm,Complex.exp_nat_mul]

theorem unitPhase_arg (z : ℂ) : (‖z‖:ℂ) * unitPhase z.arg = z := by
  rw [unitPhase,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]

theorem unitPhase_of_unit (e : ‖z‖ = 1) : unitPhase z.arg = z := by
  simpa [e] using unitPhase_arg z

theorem unitPhase_arc (r : |x| ≤ π) :
    |x| ≤ 2 * ‖unitPhase x - 1‖ := by
  have h := Real.mul_abs_le_abs_sin (x := x/2) (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right r (by norm_num))
  have b : 1/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_le_four]
  have y := (mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans h
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at y
  rw [unitPhase,Complex.norm_exp_I_mul_ofReal_sub_one]
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [y]

theorem unitPhase_lip (x y : ℝ) : ‖unitPhase x-unitPhase y‖ ≤ |x-y| := by
  have q := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)
  rw [Real.norm_eq_abs] at q
  change ‖unitPhase (x-y)-1‖ ≤ _ at q
  rwa [unitPhase_sub,div_sub_one (unitPhase_nz y),norm_div,unitPhase_norm,div_one] at q

theorem unitPhase_error (z : ℂ) : ‖z - unitPhase z.arg‖ = |‖z‖-1| := by
  have e : z - unitPhase z.arg = ((‖z‖-1:ℝ):ℂ) * unitPhase z.arg := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,unitPhase_arg]
  rw [e,norm_mul,unitPhase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]

end Sketch
end BGT.Gap.Power.Rotations
