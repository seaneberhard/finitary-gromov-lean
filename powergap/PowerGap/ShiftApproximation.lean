/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SymmetricWeight

/-! A uniform bound for integrating the symmetric density error against arbitrary bounded continuous functions. -/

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

theorem twinPoly_int (z : F) : Integrable (twinPoly z) (stdGaussian F) :=
  int_add (integrable_const _) ((int_sub (gauss_coord_int z) (integrable_const _)).div_const _)

theorem twinPoly_mass (z : F) :
    (∫ h, twinPoly z h ∂stdGaussian F) = 1 := by
  unfold twinPoly
  rw [integral_add (integrable_const _)
    ((int_sub (gauss_coord_int z) (integrable_const _)).div_const _),integral_div,
    integral_sub (gauss_coord_int _) (integrable_const _),gauss_sq]
  simp

theorem shift_l1 (z : F) :
    (∫ h, |twinWeight z h-twinPoly z h| ∂stdGaussian F) ≤ ‖z‖^4 := by
  have a := int_sub (twinWeight_int z) (twinPoly_int z)
  have b := (gauss_coord_int z).const_mul (‖z‖^2/2)
  refine (integral_mono a.abs (int_add a b) (twin_error_le z)).trans ?_
  rw [integral_add a b,integral_sub (twinWeight_int _) (twinPoly_int _),integral_const_mul,
    gauss_sq,twinWeight_mass,twinPoly_mass]
  linarith only [show 0 ≤ ‖z‖^4 by positivity]

variable {f : F → ℝ}

theorem weight_int {w : F → ℝ} (m : Integrable w (stdGaussian F))
    (c : Continuous f) (b : ∀ h, |f h| ≤ a) :
    Integrable (fun h => w h*f h) (stdGaussian F) := by
  refine (m.norm.mul_const a).mono' (m.aestronglyMeasurable.mul c.aestronglyMeasurable)
    (.of_forall fun h => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (b h) (norm_nonneg _)

theorem shift_error (z : F) (c : Continuous f) (b : ∀ h, |f h| ≤ a) :
    |(∫ h, twinWeight z h*f h ∂stdGaussian F)-(∫ h, twinPoly z h*f h ∂stdGaussian F)| ≤
      ‖z‖^4*a := by
  have m := weight_int (twinWeight_int z) c b
  have n := weight_int (twinPoly_int z) c b
  have p := int_sub (twinWeight_int z) (twinPoly_int z)
  rw [← integral_sub m n,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (int_sub m n).norm (p.abs.mul_const a) fun h => ?_).trans ?_)
  · rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (b h) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (shift_l1 z) ((abs_nonneg _).trans (b 0))

end Sketch
end BGT.Gap.Power.Rotations
