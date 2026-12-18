/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PairCoefficients

/-! Wick's identity recovers the symmetric part of every quadratic array from its centered Gaussian coefficients. -/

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

theorem centered_two_int (x y z w : F) :
    Integrable (fun g => centeredPair x y g*twoCoord z w g) (stdGaussian F) := by
  simp only [centeredPair,sub_mul]
  exact int_sub (fourCoord_int _ _ _ _) ((twoCoord_int _ _).const_mul _)

theorem centered_two (x y z w : F) :
    (∫ g, centeredPair x y g*twoCoord z w g ∂stdGaussian F) =
      ⟪x,z⟫*⟪y,w⟫+⟪x,w⟫*⟪y,z⟫ := by
  simp only [centeredPair,sub_mul]
  change (∫ g, fourCoord x y z w g-⟪x,y⟫*twoCoord z w g ∂stdGaussian F) = _
  rw [integral_sub (fourCoord_int x y z w) ((twoCoord_int _ _).const_mul _),wick4,
    integral_const_mul,show (∫ g, twoCoord z w g ∂stdGaussian F) = _ from gauss_pair z w]
  ring

omit [FiniteDimensional ℝ E] in
theorem quad_pairInt (L : I → I → E) : PairInt (quadEval e L) := by
  intro x y
  simp only [quadEval,smul_sum,smul_smul]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (centered_two_int _ _ _ _).smul_const _

omit [FiniteDimensional ℝ E] in
theorem chaos_pairInt (L : I → I → E) : PairInt (chaos e L) :=
  (quad_pairInt e L).sub (.constant _)

theorem quad_coeff (L : I → I → E) (x y : F) :
    coefficient (quadEval e L) x y =
      ∑ i, ∑ j, (⟪x,e i⟫*⟪y,e j⟫+⟪x,e j⟫*⟪y,e i⟫) • L i j := by
  simp only [coefficient,quadEval,smul_sum,smul_smul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (centered_two_int x y (e i) (e j)).smul_const (L i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (centered_two_int x y (e i) (e j)).smul_const (L i j))]
  simp only [integral_smul_const,centered_two]

theorem quad_array (L : I → I → E) (i j : I) :
    secondArray e (quadEval e L) i j = L i j+L j i := by
  classical
  rw [secondArray,quad_coeff]
  simp [OrthonormalBasis.inner_eq_ite,add_smul,sum_add_distrib,mul_ite,ite_smul]

theorem chaos_array (L : I → I → E) (i j : I) :
    secondArray e (chaos e L) i j = L i j+L j i := by
  unfold secondArray chaos
  rw [coeff_sub (quad_pairInt e L) (.constant _),coeff_const,sub_zero]
  exact quad_array e L i j

end Sketch
end BGT.Gap.Power.Rotations
