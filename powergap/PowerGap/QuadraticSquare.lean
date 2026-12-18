/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuadraticRecovery

/-! The centered second moment is at most twice the sum of squared coefficients, with equality for a symmetric array. -/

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

def arraySq (L : I → I → E) := ∑ i, ∑ j, ‖L i j‖^2

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem arraySq_nonneg (L : I → I → E) : 0 ≤ arraySq L :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [FiniteDimensional ℝ E] in
theorem pair_array_le (L : I → I → E) :
    (∑ i, ∑ j, ⟪L i j+L j i,L i j⟫) ≤ 2*arraySq L := by
  have m : (∑ i, ∑ j, ‖L j i‖^2) = arraySq L := sum_comm
  calc
    _ ≤ ∑ i, ∑ j, (3/2*‖L i j‖^2+1/2*‖L j i‖^2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have p := sq_nonneg ‖L j i-L i j‖
      rw [norm_sub_sq_real] at p
      rw [inner_add_left,real_inner_self_eq_norm_sq]
      linarith only [p]
    _ = _ := by simp only [sum_add_distrib,← Finset.mul_sum,m]; unfold arraySq; ring

omit [FiniteDimensional ℝ E] in
theorem chaos_sq_int (L : I → I → E) :
    Integrable (fun g => ‖chaos e L g‖^2) (stdGaussian F) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact chaos_pair_int e (chaos_pairInt e L) L

theorem chaos_sq (L : I → I → E) (symm : ∀ i j, L i j = L j i) :
    (∫ g, ‖chaos e L g‖^2 ∂stdGaussian F) = 2*arraySq L := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [chaos_pair e (chaos_pairInt e L)]
  unfold arraySq
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [chaos_array,symm j i,inner_add_left,real_inner_self_eq_norm_sq,two_mul]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E] in
theorem quad_split (L : I → I → E) (g : F) :
    ‖quadEval e L g‖^2 = ⟪quadEval e L g,chaos e L g⟫+⟪quadEval e L g,diagonalSum L⟫ := by
  rw [← inner_add_right,chaos,sub_add_cancel,real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ E] in
theorem quad_sq_int (L : I → I → E) :
    Integrable (fun g => ‖quadEval e L g‖^2) (stdGaussian F) := by
  simp_rw [quad_split]
  exact int_add (chaos_pair_int e (quad_pairInt e L) L) ((quad_int e L).inner_const _)

theorem quad_sq_le (L : I → I → E) :
    (∫ g, ‖quadEval e L g‖^2 ∂stdGaussian F) ≤ ‖diagonalSum L‖^2+2*arraySq L := by
  simp_rw [quad_split]
  rw [integral_add (chaos_pair_int e (quad_pairInt e L) L) ((quad_int e L).inner_const _),
    chaos_pair e (quad_pairInt e L),← inner_avg (quad_int e L),quad_mean,
    real_inner_self_eq_norm_sq,add_comm]
  simp_rw [quad_array]
  exact add_le_add le_rfl (pair_array_le L)

end Sketch
end BGT.Gap.Power.Rotations
