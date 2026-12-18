/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SelectedMoment

/-! Joint characteristic functions of linear combinations of real Gaussian vectors, with product measures on ordinary Cartesian products. -/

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
variable {a b c d r s : ℝ} {x y z w : F}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

abbrev twins (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] :=
  (stdGaussian F).prod (stdGaussian F)

def phase (x : ℝ) : ℂ := Complex.exp (↑x*Complex.I)

theorem phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by
  simp [phase,add_mul,Complex.exp_add]

theorem phase_cont : Continuous phase := by unfold phase; fun_prop

theorem phase_one (z : F) : (∫ g, phase ⟪g,z⟫ ∂stdGaussian F) =
    Complex.exp (↑(-‖z‖^2/2:ℝ)) := by
  rw [show (∫ g, phase ⟪g,z⟫ ∂stdGaussian F) = charFun (stdGaussian F) z from rfl]
  simp [charFun_stdGaussian]

def charPair (μ : Measure (F × F)) (z w : F) :=
  ∫ p, phase (⟪p.1,z⟫+⟪p.2,w⟫) ∂μ

theorem charPair_map {p : Ω → F × F} (m : Measurable p) (z w : F) :
    charPair (μ.map p) z w =
      ∫ i, phase (⟪(p i).1,z⟫+⟪(p i).2,w⟫) ∂μ := by
  exact integral_map m.aemeasurable
    (phase_cont.comp (by fun_prop : Continuous (fun j : F × F =>
      ⟪j.1,z⟫+⟪j.2,w⟫))).aestronglyMeasurable

theorem charPair_ext {ρ σ : Measure (F × F)} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (h : ∀ z w, charPair ρ z w = charPair σ z w) : ρ = σ := by
  apply (MeasurableEquiv.toLp 2 (F × F)).map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply,charFun_apply,integral_map_equiv,integral_map_equiv]
  simp_rw [WithLp.prod_inner_apply]
  exact h _ _

theorem charPair_twins (z w : F) :
    charPair (twins F) z w = Complex.exp (↑(-((‖z‖^2+‖w‖^2)/2):ℝ)) := by
  unfold charPair twins
  simp_rw [phase_add]
  rw [integral_prod_mul (fun g => phase ⟪g,z⟫) (fun h => phase ⟪h,w⟫),
    phase_one,phase_one,← Complex.exp_add,← Complex.ofReal_add]
  congr 2
  ring

def linearPair (a b c d : ℝ) (p : F × F) :=
  (a • p.1 + b • p.2, c • p.1 + d • p.2)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem linearPair_cont : Continuous (linearPair (F := F) a b c d) := by
  unfold linearPair
  fun_prop

theorem charPair_linear (a b c d : ℝ) (z w : F) :
    charPair ((twins F).map (linearPair a b c d)) z w =
      charPair (twins F) (a • z+c • w) (b • z+d • w) := by
  rw [charPair_map linearPair_cont.measurable]
  refine integral_congr_ae (.of_forall fun i => ?_)
  simp only [linearPair,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  congr 1
  ring

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem two_norms (a b c d : ℝ) (z w : F) :
    ‖a • z+c • w‖^2+‖b • z+d • w‖^2 =
      (a^2+b^2)*‖z‖^2+(c^2+d^2)*‖w‖^2+2*(a*c+b*d)*⟪z,w⟫ := by
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right]
  ring

theorem gaussian_rot (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (u : a^2+b^2 = 1) (v : c^2+d^2 = 1) (o : a*c+b*d = 0) :
    (twins F).map (linearPair a b c d) = twins F := by
  refine charPair_ext fun z w => ?_
  rw [charPair_linear,charPair_twins,charPair_twins,two_norms,u,v,o]
  simp

end Sketch
end BGT.Gap.Power.Rotations
