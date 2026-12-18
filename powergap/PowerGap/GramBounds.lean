/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramSeries

/-! Converting bounds on the two quadratic forms into bounds on their fourth traces, with the same total energy on both sides. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace ContinuousLinearMap TensorProduct
variable {I : Type} [Fintype I]
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (e : OrthonormalBasis I ℝ F)

theorem rect_adjoint (M : X →L[ℝ] Y) : ‖vec (adjoint M)‖ = ‖vec M‖ := by
  rw [← mat_vec M,← mat_swap,vec_mat,vec_mat]
  exact (commIsometry ℝ Y X).norm_map _

theorem leftGram_axes {J : Type} [Fintype J] (b : OrthonormalBasis J ℝ Y) (M : X →L[ℝ] Y) :
    vec (leftGram M) = ∑ j, dyad (adjoint M (b j)) := by
  apply TensorProduct.ext_iff_inner_right.mpr
  intro x y
  rw [← mat_inner,mat_vec,leftGram_self,← b.sum_inner_mul_inner,sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [dyad,inner_tmul,adjoint_inner_left,adjoint_inner_left,real_inner_comm (M y),mul_comm]

theorem columns_sq_le (A : I → X →L[ℝ] Y) {c : ℝ}
    (h : ∀ x, (∑ i, ‖A i x‖^2) ≤ c*‖x‖^2) :
    ‖columns A‖^2 ≤ c*∑ i, ‖vec (A i)‖^2 := by
  have u (x) : ⟪columns A,dyad x⟫ ≤ c*‖x‖^2 := by
    rw [dyad,← mat_inner,columns_test]
    exact h x
  let b := stdOrthonormalBasis ℝ Y
  rw [← real_inner_self_eq_norm_sq,Finset.mul_sum]
  change ⟪columns A,∑ i, vec (leftGram (A i))⟫ ≤ _
  rw [inner_sum]
  refine sum_le_sum fun i _ => ?_
  rw [leftGram_axes b,inner_sum,← rect_adjoint,vec_norm b,Finset.mul_sum]
  exact sum_le_sum fun _ _ => u _

theorem rows_sq_le (A : I → X →L[ℝ] Y) {c : ℝ}
    (h : ∀ y, (∑ i, ‖adjoint (A i) y‖^2) ≤ c*‖y‖^2) :
    ‖rows A‖^2 ≤ c*∑ i, ‖vec (A i)‖^2 := by
  simpa only [rows,rect_adjoint] using columns_sq_le (fun i => adjoint (A i)) h

theorem series_four_le (A : I → X →L[ℝ] Y) {c d : ℝ}
    (h : ∀ x, (∑ i, ‖A i x‖^2) ≤ c*‖x‖^2)
    (k : ∀ y, (∑ i, ‖adjoint (A i) y‖^2) ≤ d*‖y‖^2) :
    (∫ g, fourthTrace (seriesAt e A g) ∂stdGaussian F) ≤
      (c+2*d)*∑ i, ‖vec (A i)‖^2 := by
  refine (series_four e A).trans ?_
  rw [add_mul,mul_assoc (2:ℝ)]
  exact add_le_add (columns_sq_le A h)
    (mul_le_mul_of_nonneg_left (rows_sq_le A k) (by norm_num))

theorem op_four (A : X →L[ℝ] X) : ‖A‖^4 ≤ fourthTrace A := by
  have m := mat_op (vec (leftGram A))
  rw [mat_vec,show leftGram A = adjoint A*A by rfl,norm_gram] at m
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) m 2

theorem test_four (M : X ⊗[ℝ] X) {x : X} (h : ‖x‖ ≤ 1) :
    ⟪dyad x,M⟫^4 ≤ fourthTrace (mat M) := by
  have b : |⟪dyad x,M⟫| ≤ ‖mat M‖ := by
    rw [real_inner_comm M,dyad,← mat_inner]
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h).trans
        (((mat M).le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) h)))
  have u := pow_le_pow_left₀ (abs_nonneg _) b 4
  rw [Even.pow_abs (by decide : Even 4)] at u
  exact u.trans (op_four _)

end Sketch
end BGT.Gap.Power.Rotations
