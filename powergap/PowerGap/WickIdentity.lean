/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianFour

/-! The exact fourth moment of four real linear forms by expanding the polarized sum and difference. -/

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

omit [NormedSpace ℝ E] in
theorem int_add {f g : Ω → E} (a : Integrable f μ) (b : Integrable g μ) :
    Integrable (fun x => f x+g x) μ := a.add b

omit [NormedSpace ℝ E] in
theorem int_sub {f g : Ω → E} (a : Integrable f μ) (b : Integrable g μ) :
    Integrable (fun x => f x-g x) μ := a.sub b

def twoTwo (x y z w : F) (p : F × F) := twoCoord x y p.1*twoCoord z w p.2

theorem twoTwo_int (x y z w : F) : Integrable (twoTwo x y z w) (twins F) :=
  (twoCoord_int x y).mul_prod (twoCoord_int z w)

theorem twoTwo_avg (x y z w : F) :
    (∫ p, twoTwo x y z w p ∂twins F) = ⟪x,y⟫*⟪z,w⟫ :=
  (integral_prod_mul (twoCoord x y) (twoCoord z w)).trans
    (congrArg₂ (· * ·) (gauss_pair x y) (gauss_pair z w))

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem fourCoord_expand (x y z w : F) (p : F × F) :
    fourCoord x y z w (p.1+(1:ℝ) • p.2) + fourCoord x y z w (p.1+(-1:ℝ) • p.2) =
      2*(fourCoord x y z w p.1+fourCoord x y z w p.2 +
        (twoTwo x y z w p + twoTwo z w x y p) + (twoTwo x z y w p + twoTwo y w x z p) +
        (twoTwo x w y z p + twoTwo y z x w p)) := by
  simp only [fourCoord,twoTwo,twoCoord,inner_add_right,real_inner_smul_right]
  ring

theorem wick4 (x y z w : F) :
    (∫ g, fourCoord x y z w g ∂stdGaussian F) =
      ⟪x,y⟫*⟪z,w⟫+⟪x,z⟫*⟪y,w⟫+⟪x,w⟫*⟪y,z⟫ := by
  have t := integral_congr_ae (μ := twins F)
    (.of_forall fun p => fourCoord_expand x y z w p)
  have m := fourCoord_int x y z w
  have u := pull_int twins_fst m
  have v := pull_int twins_snd m
  have l (x y z w : F) : Integrable (fun p => twoTwo x y z w p + twoTwo z w x y p)
      (twins F) := (twoTwo_int x y z w).add (twoTwo_int z w x y)
  have a : Integrable (fun p => fourCoord x y z w p.1+fourCoord x y z w p.2)
      (twins F) := u.add v
  have b := l x y z w
  have c := l x z y w
  have d := l x w y z
  have ab := int_add a b
  have abc := int_add ab c
  rw [integral_add (fourCoord_add_int _ _ _ _ _) (fourCoord_add_int _ _ _ _ _),
    fourCoord_add _ _ _ _ (by norm_num),fourCoord_add _ _ _ _ (by norm_num),
    integral_const_mul,integral_add abc d,integral_add ab c,integral_add a b,
    integral_add u v,pull_avg twins_fst m,pull_avg twins_snd m,
    integral_add (twoTwo_int _ _ _ _) (twoTwo_int _ _ _ _),
    integral_add (twoTwo_int _ _ _ _) (twoTwo_int _ _ _ _),
    integral_add (twoTwo_int _ _ _ _) (twoTwo_int _ _ _ _)] at t
  simp_rw [twoTwo_avg] at t
  linarith only [t]

end Sketch
end BGT.Gap.Power.Rotations
