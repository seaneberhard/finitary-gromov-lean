/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SecondDegree
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.ComplexMGF

/-! The translation rule for a finite-dimensional standard real Gaussian. Equality of one-dimensional moment generating functions gives equality of the two measures. -/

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

theorem linear_exp (x : F) :
    Integrable (fun h => exp ⟪x,h⟫) (stdGaussian F) ∧
    (∫ h, exp ⟪x,h⟫ ∂stdGaussian F) = exp (‖x‖^2/2) := by
  simpa using gauss_exp x 1

theorem translate_integrable (u y : F) :
    integrableExpSet (fun h => ⟪h+u,y⟫) (stdGaussian F) = Set.univ := by
  refine Set.eq_univ_of_forall fun a => ?_
  change Integrable (fun h => exp (a*⟪h+u,y⟫)) (stdGaussian F)
  simp only [inner_add_right,mul_add,exp_add,real_inner_comm y]
  exact (gauss_exp y a).1.mul_const _

theorem translate_mgf (u y : F) :
    mgf (fun h => ⟪h+u,y⟫) (stdGaussian F) =
      mgf (fun h => ⟪h,y⟫) ((stdGaussian F).tilted (fun h => ⟪u,h⟫)) := by
  funext a
  unfold mgf
  rw [integral_exp_tilted]
  have eq (h : F) : ⟪u,h⟫+a*⟪h,y⟫ = ⟪u+a • y,h⟫ := by
    rw [inner_add_left,real_inner_smul_left,real_inner_comm y h]
  simp only [Pi.add_apply,eq]
  rw [(linear_exp (u+a • y)).2,(linear_exp u).2]
  simp only [inner_add_right,mul_add,exp_add,real_inner_comm y]
  rw [integral_mul_const,(gauss_exp y a).2,← exp_add,← exp_sub,norm_add_sq_real,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right,real_inner_comm y u]
  congr 1
  ring

theorem translate_law (u : F) : MeasurePreserving (fun h => h+u) (stdGaussian F)
    ((stdGaussian F).tilted (fun h => ⟪u,h⟫)) := by
  refine ⟨by fun_prop,Measure.ext_of_charFun ?_⟩
  funext y
  have eq := eqOn_complexMGF_of_mgf (translate_mgf u y) (x := Complex.I)
    (by simp [translate_integrable])
  rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simpa only [complexMGF,mul_comm Complex.I] using eq

def translateWeight (u h : F) := exp (⟪u,h⟫-‖u‖^2/2)

theorem translate_avg (u : F) {H : F → E} (c : Continuous H) :
    (∫ g, H (g+u) ∂stdGaussian F) = ∫ g, translateWeight u g • H g ∂stdGaussian F := by
  rw [pull_cont (translate_law u) c,integral_tilted,(linear_exp u).2]
  simp only [translateWeight,exp_sub]

end Sketch
end BGT.Gap.Power.Rotations
