/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedBound

/-! Hilbert space valued quadratic forms in a standard Gaussian vector. The centering and coefficients are defined without reference to a basis. -/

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

def centeredPair (x y g : F) := twoCoord x y g-⟪x,y⟫

def coefficient (H : F → E) (x y : F) :=
  ∫ g, centeredPair x y g • H g ∂stdGaussian F

def quadEval (L : I → I → E) (g : F) :=
  ∑ i, ∑ j, twoCoord (e i) (e j) g • L i j

def diagonalSum (L : I → I → E) := ∑ i, L i i

def chaos (L : I → I → E) (g : F) := quadEval e L g-diagonalSum L

def secondArray (H : F → E) (i j : I) := coefficient H (e i) (e j)

omit [FiniteDimensional ℝ E] [BorelSpace F] in
theorem secondArray_symm (H : F → E) (i j : I) : secondArray e H i j = secondArray e H j i := by
  simp only [secondArray,coefficient,centeredPair,twoCoord,real_inner_comm (e j) (e i),
    mul_comm ⟪e i,_⟫ ⟪e j,_⟫]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E] in
theorem chaos_eq (L : I → I → E) (g : F) :
    chaos e L g = ∑ i, ∑ j, centeredPair (e i) (e j) g • L i j := by
  classical
  simp [chaos,quadEval,diagonalSum,centeredPair,sub_smul,sum_sub_distrib,
    OrthonormalBasis.inner_eq_ite,ite_smul]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E] in
theorem quad_cont (L : I → I → E) : Continuous (quadEval e L) := by
  unfold quadEval twoCoord
  fun_prop

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E] in
theorem chaos_cont (L : I → I → E) : Continuous (chaos e L) :=
  (quad_cont e L).sub continuous_const

theorem centered_int (x y : F) : Integrable (centeredPair x y) (stdGaussian F) :=
  int_sub (twoCoord_int x y) (integrable_const _)

theorem centered_mean (x y : F) : (∫ g, centeredPair x y g ∂stdGaussian F) = 0 := by
  unfold centeredPair
  rw [integral_sub (twoCoord_int x y) (integrable_const _)]
  simp [twoCoord,gauss_pair]

omit [FiniteDimensional ℝ E] in
theorem quad_int (L : I → I → E) : Integrable (quadEval e L) (stdGaussian F) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (twoCoord_int _ _).smul_const _

omit [FiniteDimensional ℝ E] in
theorem chaos_int (L : I → I → E) : Integrable (chaos e L) (stdGaussian F) :=
  int_sub (quad_int e _) (integrable_const _)

theorem quad_mean (L : I → I → E) :
    (∫ g, quadEval e L g ∂stdGaussian F) = diagonalSum L := by
  classical
  unfold quadEval
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (twoCoord_int (e i) (e j)).smul_const (L i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (twoCoord_int (e i) (e j)).smul_const (L i j))]
  simp [integral_smul_const,twoCoord,gauss_pair,OrthonormalBasis.inner_eq_ite,ite_smul]

theorem chaos_mean (L : I → I → E) : (∫ g, chaos e L g ∂stdGaussian F) = 0 := by
  unfold chaos
  rw [integral_sub (quad_int e L) (integrable_const _),quad_mean]
  simp

end Sketch
end BGT.Gap.Power.Rotations
