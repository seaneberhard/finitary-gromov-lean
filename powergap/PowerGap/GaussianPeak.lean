/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.WeakLaw
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! A symmetric exponential test controls caps at both possible signs of a Gaussian direction. -/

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
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
variable {r a ε : ℝ} {g z x y : F}

theorem gauss_exp (z : F) (a : ℝ) :
    Integrable (fun g => exp (a*⟪z,g⟫)) (stdGaussian F) ∧
    (∫ g, exp (a*⟪z,g⟫) ∂stdGaussian F) = exp (‖z‖^2*a^2/2) := by
  let L := innerSL ℝ z
  have e := IsGaussian.map_eq_gaussianReal (μ := stdGaussian F) L
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian,show ‖L‖ = ‖z‖ from
    innerSL_apply_norm ℝ z] at e
  have c : Continuous (fun b : ℝ => exp (a*b)) := by fun_prop
  constructor
  · refine (integrable_map_measure c.aestronglyMeasurable L.continuous.aemeasurable).mp ?_
    rw [e]
    exact integrable_exp_mul_gaussianReal a
  · have w := integral_map (μ := stdGaussian F) L.continuous.aemeasurable
      c.aestronglyMeasurable
    refine w.symm.trans ?_
    rw [e]
    change mgf (fun b => b) _ a = _
    simp only [mgf_fun_id_gaussianReal,zero_mul,zero_add,Real.coe_toNNReal _ (sq_nonneg _)]

def peak (a : ℝ) (z g : F) :=
  (exp (a*⟪z,g⟫) + exp (-a*⟪z,g⟫)) / exp (a^2/2)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem peak_pos (a : ℝ) (z g : F) : 0 < peak a z g := by unfold peak; positivity

theorem peak_integrable (a : ℝ) (z : F) :
    Integrable (peak a z) (stdGaussian F) :=
  ((gauss_exp z a).1.add (gauss_exp z (-a)).1).div_const _

theorem peak_mean (a : ℝ) (p : ‖z‖ ≤ 1) :
    (∫ g, peak a z g ∂stdGaussian F) ≤ 2 := by
  unfold peak
  rw [integral_div,integral_add (gauss_exp z a).1 (gauss_exp z (-a)).1,
    (gauss_exp z a).2,(gauss_exp z (-a)).2,neg_sq,div_le_iff₀ (exp_pos _),two_mul]
  have y : ‖z‖^2*a^2/2 ≤ a^2/2 := by
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) p)
  exact add_le_add (exp_le_exp.mpr y) (exp_le_exp.mpr y)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem peak_high (p : 0 ≤ a) (h : a ≤ |⟪z,g⟫|) : exp (a^2/2) ≤ peak a z g := by
  have y := mul_le_mul_of_nonneg_left h p
  rw [peak,le_div_iff₀ (exp_pos _),← Real.exp_add,show a^2/2+a^2/2=a*a by ring]
  rcases le_total 0 ⟪z,g⟫ with r|r
  · rw [abs_of_nonneg r] at y
    exact (exp_le_exp.mpr y).trans (le_add_of_nonneg_right (exp_pos _).le)
  · rw [abs_of_nonpos r,mul_neg,← neg_mul] at y
    exact (exp_le_exp.mpr y).trans (le_add_of_nonneg_left (exp_pos _).le)

end Sketch
end BGT.Gap.Power.Rotations
