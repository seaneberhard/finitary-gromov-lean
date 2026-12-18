/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianPairLaw

/-! Two noisy observations of the same standard vector have scalar cross covariance equal to the square of the original correlation. -/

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
  {a b r s : ℝ} {G H J : F → E}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

variable {p : Ω → F × F}

abbrev triples (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] := (stdGaussian F).prod (twins F)

def sharedInput (r a : ℝ) (p : F × F × F) := (r • p.1+a • p.2.1,r • p.1+a • p.2.2)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem common_cont : Continuous (sharedInput (F := F) r a) := by unfold sharedInput; fun_prop

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem common_phase (r a : ℝ) (x y : F) (p : F × F × F) :
    phase (⟪(sharedInput r a p).1,x⟫+⟪(sharedInput r a p).2,y⟫) =
      phase ⟪p.1,r • (x+y)⟫ * phase (⟪p.2.1,a • x⟫ + ⟪p.2.2,a • y⟫) := by
  rw [← phase_add]
  simp only [sharedInput,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  congr 1
  ring

theorem char_common (u : r^2+a^2 = 1) (x y : F) :
    charPair ((triples F).map (sharedInput r a)) x y = pairForm (r^2) x y := by
  rw [charPair_map common_cont.measurable]
  simp_rw [common_phase]
  rw [integral_prod_mul (fun g => phase ⟪g,r • (x+y)⟫)
    (fun w : F × F => phase (⟪w.1,a • x⟫+⟪w.2,a • y⟫)),phase_one]
  change _ * charPair (twins F) (a • x) (a • y) = _
  rw [charPair_twins,← Complex.exp_add,← Complex.ofReal_add,pairForm]
  congr 2
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real]
  linear_combination -(‖x‖^2+‖y‖^2)/2*u

theorem common_law (u : r^2+a^2 = 1) (v : (r^2)^2+b^2 = 1) :
    MeasurePreserving (sharedInput r a) (triples F) (corrMeasure F (r^2) b) :=
  corr_pair_preserving common_cont.measurable v (char_common u)

end Sketch
end BGT.Gap.Power.Rotations
