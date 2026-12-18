/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AverageExpansion

/-! Basic integrability estimates for square-integrable Hilbert space valued fields and for pairs having prescribed marginals. -/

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

def meanPower (H : F → E) := ∫ g, ‖H g‖^2 ∂stdGaussian F

structure SquareField (H : F → E) : Prop where
  cont : Continuous H
  int : Integrable H (stdGaussian F)
  sq : Integrable (fun g => ‖H g‖^2) (stdGaussian F)

theorem inner_two (v w : E) : ‖⟪v,w⟫‖ ≤ ‖v‖^2+‖w‖^2 :=
  (norm_inner_le_norm (𝕜 := ℝ) v w).trans
    (by nlinarith only [sq_nonneg (‖v‖-‖w‖),sq_nonneg ‖v‖,sq_nonneg ‖w‖])

theorem square_inner_int {f g : Ω → E} (x : Integrable f μ) (y : Integrable g μ)
    (p : Integrable (fun z => ‖f z‖^2) μ) (q : Integrable (fun z => ‖g z‖^2) μ) :
    Integrable (fun z => ⟪f z,g z⟫) μ :=
  (int_add p q).mono' (x.aestronglyMeasurable.inner y.aestronglyMeasurable)
    (.of_forall fun _ => inner_two _ _)

omit [BorelSpace F] in
theorem SquareField.cross (c : SquareField H) (d : SquareField G) {x y : Ω → F}
    (p : MeasurePreserving x μ (stdGaussian F)) (q : MeasurePreserving y μ (stdGaussian F)) :
    Integrable (fun z => ⟪H (x z),G (y z)⟫) μ :=
  square_inner_int (pull_int p c.int) (pull_int q d.int) (pull_int p c.sq) (pull_int q d.sq)

omit [BorelSpace F] in
theorem SquareField.sub (c : SquareField H) (d : SquareField G) :
    SquareField (fun x => H x-G x) := by
  refine ⟨c.cont.sub d.cont,int_sub c.int d.int,?_⟩
  simp only [norm_sub_sq_real]
  exact int_add (int_sub c.sq ((square_inner_int c.int d.int c.sq d.sq).const_mul _)) d.sq

omit [BorelSpace F] in
theorem SquareField.smul (c : SquareField H) (a : ℝ) :
    SquareField (fun x => a • H x) := by
  refine ⟨continuous_const.smul c.cont,c.int.smul _,?_⟩
  simp only [norm_smul,mul_pow]
  exact c.sq.const_mul _

omit [BorelSpace F] [InnerProductSpace ℝ E] in
theorem SquareField.const (v : E) : SquareField (fun _ : F => v) :=
  ⟨continuous_const,integrable_const _,integrable_const _⟩

omit [InnerProductSpace ℝ E] in
theorem SquareField.bounded (c : Continuous H) (b : ∀ g, ‖H g‖ ≤ 1) : SquareField H := by
  refine ⟨c,unit_integrable c.aestronglyMeasurable b,unit_integrable (c := 1) (by fun_prop) ?_⟩
  intro g
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) (b g)

omit [InnerProductSpace ℝ E] in
theorem SquareField.fourth (c : SquareField H) :
    Integrable (fun g => ‖g‖^4*‖H g‖) (stdGaussian F) := by
  have d := c.cont
  refine (int_add (gaussPow 8) c.sq).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^4*‖H x‖)]
  nlinarith only [sq_nonneg (‖x‖^4-‖H x‖),sq_nonneg (‖x‖^4+‖H x‖)]

end Sketch
end BGT.Gap.Power.Rotations
