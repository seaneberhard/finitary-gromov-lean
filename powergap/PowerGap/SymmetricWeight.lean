/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TranslateGaussian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The density for two opposite shifts has a quadratic approximation with fourth-order error in L¹. A one-sided polynomial minorant and exact mass give both sides of the estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x y z h : F} {a b r s u v : ℝ}

def twinWeight (z h : F) := (translateWeight z h+translateWeight (-z) h)/2

def twinPoly (z h : F) := 1+(⟪z,h⟫^2-‖z‖^2)/2

theorem cosh_min (s : ℝ) : 1+s^2/2 ≤ cosh s := by
  have q (x : ℝ) (p : 0 ≤ x) : x^2 ≤ sinh x^2 :=
    pow_le_pow_left₀ p (Real.self_le_sinh_iff.mpr p) _
  have w : (s/2)^2 ≤ sinh (s/2)^2 := by
    rcases le_total 0 (s/2) with h|h
    · exact q _ h
    simpa only [neg_sq,sinh_neg] using q (-(s/2)) (neg_nonneg.mpr h)
  have m := cosh_two_mul (s/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at m
  linarith only [m,w,cosh_sq_sub_sinh_sq (s/2)]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem twinWeight_formula (z h : F) :
    twinWeight z h = exp (-(‖z‖^2/2))*cosh ⟪z,h⟫ := by
  simp only [twinWeight,translateWeight,inner_neg_left,norm_neg,sub_eq_add_neg,exp_add,
    Real.cosh_eq]
  ring

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem twin_error_le (z h : F) :
    |twinWeight z h-twinPoly z h| ≤ twinWeight z h-twinPoly z h + (‖z‖^2/2)*⟪z,h⟫^2 := by
  have p : (1-‖z‖^2/2)*(1+⟪z,h⟫^2/2) ≤ twinWeight z h := by
    rw [twinWeight_formula]
    exact mul_le_mul (by linarith only [add_one_le_exp (-(‖z‖^2/2))])
      (cosh_min _) (by positivity) (exp_pos _).le
  rw [twinPoly]
  exact abs_le.mpr ⟨by linarith only [p],le_add_of_nonneg_right (by positivity)⟩

theorem translate_int (z : F) : Integrable (translateWeight z) (stdGaussian F) := by
  unfold translateWeight
  simp_rw [exp_sub]
  exact (linear_exp z).1.div_const _

theorem translate_mass (z : F) :
    (∫ h, translateWeight z h ∂stdGaussian F) = 1 := by
  unfold translateWeight
  simp_rw [exp_sub]
  rw [integral_div,(linear_exp z).2,div_self (exp_pos _).ne']

theorem twinWeight_int (z : F) : Integrable (twinWeight z) (stdGaussian F) :=
  (int_add (translate_int z) (translate_int (-z))).div_const _

theorem twinWeight_mass (z : F) :
    (∫ h, twinWeight z h ∂stdGaussian F) = 1 := by
  unfold twinWeight
  rw [integral_div,integral_add (translate_int _) (translate_int _),translate_mass,translate_mass]
  norm_num

end Sketch
end BGT.Gap.Power.Rotations
