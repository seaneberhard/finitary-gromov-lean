/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuadraticCopies

/-! The sum and difference rotation converts the centered pairing exactly into a bilinear contraction in two independent inputs. -/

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

open TensorProduct ContinuousLinearMap

def crossQuad (L : I → I → E) (p : F × F) :=
  ∑ i, ∑ j, (⟪e i,p.2⟫*⟪e j,p.1⟫) • L i j

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem difference_pair (x y : F) (p : F × F) :
    twoCoord x y (bisect p).1-twoCoord x y (bisect p).2 =
      ⟪x,p.2⟫*⟪y,p.1⟫+⟪y,p.2⟫*⟪x,p.1⟫ := by
  simp only [twoCoord,bisect,linearPair,inner_add_right,real_inner_smul_right]
  linear_combination 2*(⟪x,p.2⟫*⟪y,p.1⟫+⟪y,p.2⟫*⟪x,p.1⟫)*halfRoot_sq

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E] in
theorem difference_quad (L : I → I → E) (symm : ∀ i j, L i j = L j i) (p : F × F) :
    quadEval e L (bisect p).1-quadEval e L (bisect p).2 = (2:ℝ) • crossQuad e L p := by
  simp only [quadEval,crossQuad,← sum_sub_distrib,← sub_smul,difference_pair,add_smul,
    sum_add_distrib,two_smul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm i j]

def blocks (L : I → I → F ⊗[ℝ] F) (i j : I) := mat (L i j)

omit [MeasurableSpace F] [BorelSpace F] in
theorem cross_matrix (L : I → I → F ⊗[ℝ] F) (p : F × F) :
    mat (crossQuad e L p) = twice e (blocks L) p := by
  simp only [crossQuad,map_sum,map_smul,twice,seriesAt,smul_sum,smul_smul,blocks]

omit [MeasurableSpace F] [BorelSpace F] in
theorem bunch_energy (L : I → I → F ⊗[ℝ] F) :
    (∑ i, ‖vec (bunch e (blocks L) i)‖^2) = arraySq L := by
  simp only [bunch,stacked_energy,blocks,vec_mat,arraySq]
  exact sum_comm

theorem scalar_barrier {x a : ℝ} (p : 0 < a) :
    2*x ≤ 2*a+2*(a^3)⁻¹*x^4 := by
  rcases le_total x a with h|h
  · exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_assoc, mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2),le_inv_mul_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le h 3)
    (p.le.trans h)).trans_eq (pow_succ _ 3).symm

omit [MeasurableSpace F] [BorelSpace F] in
theorem rotated_test {L : I → I → F ⊗[ℝ] F} (symm : ∀ i j, L i j = L j i)
    {f : F → F} (b : ∀ g, ‖f g‖ ≤ 1) {a : ℝ} (p : 0 < a) (g : F × F) :
    differenced e (fun x => dyad (f x)) L (bisect g) ≤
      2*a+2*(a^3)⁻¹*fourthTrace (twice e (blocks L) g) := by
  rw [differenced,difference_quad e L symm,real_inner_smul_right,← cross_matrix]
  exact (scalar_barrier p).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (test_four _ (b _)) (by positivity)))

end Sketch
end BGT.Gap.Power.Rotations
