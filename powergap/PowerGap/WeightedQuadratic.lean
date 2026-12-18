/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.QuadraticCriterion
public import PowerGap.ResidualCut

/-! The cost of the quadratic Taylor term scales with the mean square of the field. The rotated test keeps this weight before averaging. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace TensorProduct ContinuousLinearMap
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)
  {f : F → F} {a b r : ℝ} {D : F ⊗[ℝ] F}

omit [MeasurableSpace F] [BorelSpace F] in
theorem weighted_barrier (p : 0 < r) {x : F} (w : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    2*⟪dyad x,M⟫ ≤ 2*r*‖x‖^2+2*(r^3)⁻¹*fourthTrace (mat M) := by
  have c : |⟪dyad x,M⟫| ≤ ‖mat M‖*‖x‖^2 := by
    rw [real_inner_comm M,dyad,← mat_inner,sq,← mul_assoc]
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_right ((mat M).le_opNorm x) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans c)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (scalar_barrier p) (sq_nonneg ‖x‖)).trans ?_
  rw [add_mul,mul_assoc (2*(r^3)⁻¹)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) w)).trans (op_four _))
    (by positivity))

omit [MeasurableSpace F] [BorelSpace F] in
theorem weighted_test {L : I → I → F ⊗[ℝ] F} (symm : ∀ i j, L i j = L j i)
    (w : ∀ g, ‖f g‖ ≤ 1) (p : 0 < r) (g : F × F) :
    differenced e (outerField f) L (bisect g) - 2*r*‖f (bisect g).1‖^2 ≤
      0+2*(r^3)⁻¹*fourthTrace (twice e (blocks L) g) := by
  rw [zero_add,sub_le_iff_le_add',differenced,difference_quad e L symm,
    real_inner_smul_right,← cross_matrix]
  exact weighted_barrier p (w _) _

theorem weighted_criterion (c : Continuous f) (w : ∀ g, ‖f g‖ ≤ 1) (p : 0 < r)
    (h : ∀ x, (∑ i, ‖bundle e f i x‖^2) ≤ a*‖x‖^2)
    (k : ∀ y, (∑ i, ‖adjoint (bundle e f i) y‖^2) ≤ b*‖y‖^2) :
    arraySq (dyadArray e f) ≤ 2*r*meanSq f+
      (2*(r^3)⁻¹*3)*((a+2*b)*arraySq (dyadArray e f)) := by
  have m := pull_int bisect_law (diff_int e (outer_cont c) (outer_bound w) (dyadArray e f))
  have y := pull_int bisect_law (pull_int twins_fst (meanSq_int c w))
  have z := double_series e (slices e f) (slices_symm e c w) h k
    (m.sub (y.const_mul (2*r))) (by positivity : 0 ≤ 2*(r^3)⁻¹)
    (weighted_test e (secondArray_symm e (outerField f)) w p)
  unfold slices dyadArray at z
  rw [bunch_energy,zero_add] at z
  rw [← sub_le_iff_le_add']
  unfold dyadArray meanSq
  refine le_trans (le_of_eq ?_) z
  unfold dyadArray at m
  simp only [Pi.sub_apply]
  rw [integral_sub m (y.const_mul (2*r)),integral_const_mul,rotate_dual e (outer_cont c)
    (outer_bound w),pull_avg bisect_law (pull_int twins_fst (meanSq_int c w)),
    pull_avg twins_fst (meanSq_int c w)]

end Sketch
end BGT.Gap.Power.Rotations
