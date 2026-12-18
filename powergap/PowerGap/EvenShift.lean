/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ShiftApproximation

/-! An even test has the same average under either of two opposite Gaussian shifts. Its shift expansion only needs a uniform bound on the test. -/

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

theorem negate_average (H : F → E) :
    (∫ g, H (-g) ∂stdGaussian F) = ∫ g, H g ∂stdGaussian F :=
  rotate_average (LinearIsometryEquiv.neg ℝ) H

variable {f : F → ℝ}

theorem even_weight (z : F) (c : Continuous f)
    (b : ∀ h, |f h| ≤ a) (ev : ∀ h, f (-h) = f h) :
    (∫ h, f (h+z) ∂stdGaussian F) = ∫ h, twinWeight z h*f h ∂stdGaussian F := by
  have m : (∫ h, f (h+-z) ∂stdGaussian F) = ∫ h, f (h+z) ∂stdGaussian F := by
    rw [← negate_average (fun h => f (h+-z))]
    simp only [← neg_add,ev]
  have l := weight_int (translate_int z) c b
  have n := weight_int (translate_int (-z)) c b
  rw [translate_avg (-z) c,translate_avg z c] at m
  rw [translate_avg z c]
  simp only [smul_eq_mul] at m
  simp only [twinWeight,div_mul_eq_mul_div,add_mul,smul_eq_mul]
  rw [integral_div,integral_add l n,m]
  ring

def secondWeight (x h : F) := ⟪x,h⟫^2-‖x‖^2

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
theorem poly_scaled (x h : F) (s : ℝ) :
    twinPoly (s • x) h = 1+(s^2/2)*secondWeight x h := by
  rw [twinPoly,secondWeight,norm_smul,real_inner_smul_left,mul_pow,mul_pow,
    Real.norm_eq_abs,sq_abs]
  ring

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
theorem secondWeight_eq (x h : F) : secondWeight x h = centeredPair x x h := by
  rw [secondWeight,centeredPair,twoCoord,sq,real_inner_self_eq_norm_sq]

theorem even_error (x : F) (s : ℝ) (c : Continuous f)
    (b : ∀ h, |f h| ≤ a) (ev : ∀ h, f (-h) = f h) :
    |(∫ h, f (h+s • x) ∂stdGaussian F) -
      (∫ h, (1+(s^2/2)*centeredPair x x h)*f h ∂stdGaussian F)| ≤
      s^4*(‖x‖^4*a) := by
  rw [even_weight _ c b ev]
  have p := shift_error (s • x) c b
  simpa only [poly_scaled,secondWeight_eq,norm_smul,mul_pow,Real.norm_eq_abs,
    Even.pow_abs (by decide : Even 4),mul_assoc] using p

end Sketch
end BGT.Gap.Power.Rotations
