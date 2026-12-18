/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianPairs

/-! Scaling, adding and rotating independent standard vectors, with integral change of variables at measurable maps. -/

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

variable {Δ : Type} [MeasurableSpace Δ] {ρ : Measure Δ} {X : Ω → Δ} {f : Δ → E}

omit [NormedSpace ℝ E] in
theorem pull_int (h : MeasurePreserving X μ ρ) (b : Integrable f ρ) :
    Integrable (fun g => f (X g)) μ :=
  h.integrable_comp_of_integrable b

theorem pull_avg (h : MeasurePreserving X μ ρ) (b : Integrable f ρ) :
    (∫ g, f (X g) ∂μ) = ∫ g, f g ∂ρ := by
  have v := b.aestronglyMeasurable
  rw [← h.map_eq] at v
  exact (integral_map h.measurable.aemeasurable v).symm.trans (by rw [h.map_eq])

theorem pull_cont [TopologicalSpace Δ] [SecondCountableTopology Δ] [OpensMeasurableSpace Δ] (h : MeasurePreserving X μ ρ)
    (b : Continuous f) : (∫ g, f (X g) ∂μ) = ∫ g, f g ∂ρ := by
  exact (integral_map h.measurable.aemeasurable b.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

omit [BorelSpace F] in
theorem twins_fst : MeasurePreserving Prod.fst (twins F) (stdGaussian F) := by
  refine ⟨measurable_fst,?_⟩
  simp [twins,Measure.map_fst_prod]

omit [BorelSpace F] in
theorem twins_snd : MeasurePreserving Prod.snd (twins F) (stdGaussian F) := by
  refine ⟨measurable_snd,?_⟩
  simp [twins,Measure.map_snd_prod]

def mixGauss (a b : ℝ) (p : F × F) := a • p.1+b • p.2

omit [FiniteDimensional ℝ F] [BorelSpace F] [MeasurableSpace F] in
theorem mix_cont : Continuous (mixGauss (F := F) a b) := by unfold mixGauss; fun_prop

theorem mix_law (h : a^2+b^2 = 1) :
    MeasurePreserving (mixGauss a b) (twins F) (stdGaussian F) := by
  have y : MeasurePreserving (linearPair a b (-b) a) (twins F) (twins F) :=
    ⟨linearPair_cont.measurable,gaussian_rot F h (by linarith only [h]) (by ring)⟩
  exact twins_fst.comp y

theorem scaled_law (e : a^2+b^2 = r^2) (p : 0 < r) :
    (twins F).map (mixGauss a b) = (stdGaussian F).map (fun x => r • x) := by
  have w : (a/r)^2+(b/r)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,e,div_self (by positivity)]
  rw [← (mix_law (F := F) w).map_eq,Measure.map_map (by fun_prop) mix_cont.measurable]
  congr 1
  funext u
  rw [Function.comp_apply,mixGauss,mixGauss,smul_add,smul_smul,smul_smul,
    mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']

theorem scaled_avg (e : a^2+b^2 = r^2) (p : 0 < r) {f : F → E} (c : Continuous f) :
    (∫ g, f (mixGauss a b g) ∂twins F) = ∫ g, f (r • g) ∂stdGaussian F := by
  rw [← integral_map mix_cont.measurable.aemeasurable c.aestronglyMeasurable,scaled_law e p,
    integral_map (Measurable.aemeasurable (by fun_prop)) c.aestronglyMeasurable]

omit [NormedSpace ℝ E] in
theorem scaled_int (e : a^2+b^2 = r^2) (p : 0 < r) {f : F → E} (c : Continuous f)
    (m : Integrable (fun g => f (r • g)) (stdGaussian F)) :
    Integrable (fun g => f (mixGauss a b g)) (twins F) := by
  refine Integrable.comp_measurable ?_ mix_cont.measurable
  rw [scaled_law e p]
  exact (integrable_map_measure c.aestronglyMeasurable
    (Measurable.aemeasurable (by fun_prop))).mpr m

theorem add_law (s : ℝ) {f : F → E} (c : Continuous f) :
    (∫ g, f (g.1+s • g.2) ∂twins F) = ∫ g, f (√(1+s^2) • g) ∂stdGaussian F := by
  have h : (1:ℝ)^2+s^2 = (√(1+s^2))^2 := by rw [one_pow,Real.sq_sqrt (by positivity)]
  simpa only [mixGauss,one_smul] using scaled_avg h (by positivity) c

end Sketch
end BGT.Gap.Power.Rotations
