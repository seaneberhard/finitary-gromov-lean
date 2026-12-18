/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SmallCorrelation

/-! A pair of standard Gaussian vectors with scalar cross covariance is recognized by its characteristic function. This also identifies its correlation with the one defined by mixing independent vectors. -/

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

def corrMap (r a : ℝ) (p : F × F) := (p.1,mixGauss r a p)

abbrev corrMeasure (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [FiniteDimensional ℝ F] (r a : ℝ) :=
  (twins F).map (corrMap r a)

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
theorem corrMap_cont : Continuous (corrMap (F := F) r a) :=
  continuous_fst.prodMk mix_cont

theorem corrMap_law (r a : ℝ) :
    MeasurePreserving (corrMap r a) (twins F) (corrMeasure F r a) :=
  ⟨corrMap_cont.measurable,rfl⟩

def pairForm (r : ℝ) (x y : F) :=
  Complex.exp (↑(-((‖x‖^2+‖y‖^2+2*r*⟪x,y⟫)/2):ℝ))

theorem char_corr (u : r^2+a^2 = 1) (x y : F) :
    charPair (corrMeasure F r a) x y = pairForm r x y := by
  have e : corrMap (F := F) r a = linearPair 1 0 r a := by
    funext p
    simp [corrMap,linearPair,mixGauss]
  unfold corrMeasure
  rw [e,charPair_linear,charPair_twins,two_norms,u]
  simp [pairForm]

theorem corr_pair_preserving [IsFiniteMeasure μ] (m : Measurable p) (u : r^2+a^2 = 1)
    (c : ∀ x y, charPair (μ.map p) x y = pairForm r x y) :
    MeasurePreserving p μ (corrMeasure F r a) :=
  ⟨m,charPair_ext fun x y => (c x y).trans (char_corr u x y).symm⟩

def pairProduct (H : F → E) (p : F × F) := ⟪H p.1,H p.2⟫

theorem corr_pair_int (c : SquareField H) (u : r^2+a^2 = 1) :
    Integrable (pairProduct H) (corrMeasure F r a) := by
  have m : Continuous (pairProduct H) := (c.cont.comp continuous_fst).inner
    (c.cont.comp continuous_snd)
  exact (integrable_map_measure m.aestronglyMeasurable corrMap_cont.aemeasurable).mpr
    (corr_int c c u)

theorem pair_avg (c : SquareField H) (u : r^2+a^2 = 1)
    (m : MeasurePreserving p μ (corrMeasure F r a)) :
    (∫ w, pairProduct H (p w) ∂μ) = gaussCorr H H r a :=
  (pull_avg m (corr_pair_int c u)).trans
    (pull_avg (corrMap_law r a) (corr_pair_int c u)).symm

end Sketch
end BGT.Gap.Power.Rotations
