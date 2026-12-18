/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DoubleSeries

/-! Replacing the centered quadratic form by the difference of two independent copies preserves its pairing with a field on the first input. -/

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
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {x y : F} {H : F → E}

def differenced (H : F → E) (L : I → I → E) (p : F × F) :=
  ⟪H p.1,quadEval e L p.1-quadEval e L p.2⟫

omit [FiniteDimensional ℝ E] in
theorem diff_int (c : Continuous H) (b : ∀ g, ‖H g‖ ≤ 1) (L : I → I → E) :
    Integrable (differenced e H L) (twins F) := by
  have m := quad_int e L
  have d : Continuous (differenced e H L) :=
    (c.comp continuous_fst).inner (((quad_cont e L).comp continuous_fst).sub
      ((quad_cont e L).comp continuous_snd))
  refine (int_sub (pull_int twins_fst m) (pull_int twins_snd m)).norm.mono'
    d.aestronglyMeasurable (.of_forall fun p => ?_)
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (b _))

theorem diff_avg (c : Continuous H) (b : ∀ g, ‖H g‖ ≤ 1) (L : I → I → E) :
    (∫ p, differenced e H L p ∂twins F) = ∫ g, ⟪H g,chaos e L g⟫ ∂stdGaussian F := by
  rw [integral_prod _ (diff_int e c b L)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  change (∫ y, ⟪H g,quadEval e L g-quadEval e L y⟫ ∂stdGaussian F) = ⟪H g,chaos e L g⟫
  rw [integral_inner (int_sub (integrable_const (quadEval e L g)) (quad_int e L)),
    integral_sub (integrable_const _) (quad_int e L),quad_mean]
  simp [chaos]

def halfRoot : ℝ := √(1/2)

theorem halfRoot_sq : halfRoot^2 = 1/2 := Real.sq_sqrt (by norm_num)

def bisect (p : F × F) := linearPair halfRoot halfRoot halfRoot (-halfRoot) p

theorem bisect_law : MeasurePreserving (bisect (F := F)) (twins F) (twins F) := by
  refine ⟨linearPair_cont.measurable,gaussian_rot F ?_ ?_ ?_⟩
  · rw [halfRoot_sq]; norm_num
  · rw [neg_sq,halfRoot_sq]; norm_num
  · ring

theorem rotate_dual (c : Continuous H) (b : ∀ g, ‖H g‖ ≤ 1) :
    (∫ p, differenced e H (secondArray e H) (bisect p) ∂twins F) = arraySq (secondArray e H) := by
  rw [pull_avg bisect_law (diff_int e c b _),diff_avg e c b,quad_duality e (.bounded c b)]

end Sketch
end BGT.Gap.Power.Rotations
