/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SkewSmall

/-! The fourth moment of a Gaussian vector under an arbitrary linear map is controlled by its Hilbert–Schmidt norm alone. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ProbabilityTheory MeasureTheory InnerProductSpace
set_option exponentiation.threshold 25000000
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {a b r : ℝ} {x y z w g h : F}

variable {t k q : ℕ} {big : 6000001 ≤ t}

variable {ν μ : Law F} {f : F → F} {P : Finset (Rot F)}

variable {W Z : Rot F → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ : ℝ}

open TensorProduct
variable {M N : F ⊗[ℝ] F} {U V R : Rot F} {s L : ℝ}

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

open ContinuousLinearMap
variable {D X Y : F →L[ℝ] F} {f₁ f₂ : F → F}

open Submodule
variable {Q T : Submodule ℝ F}

omit [MeasurableSpace F] [BorelSpace F] in
theorem vec_adjoint (X : F →L[ℝ] F) : ‖vec (adjoint X)‖ = ‖vec X‖ := by
  rw [← mat_vec X,← mat_swap,vec_mat,vec_mat]
  exact (commIsometry ℝ F F).norm_map _

omit [MeasurableSpace F] [BorelSpace F] in
theorem vec_left_contraction (b : ‖X‖ ≤ 1) (Y : F →L[ℝ] F) :
    ‖vec (X*Y)‖ ≤ ‖vec Y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  let e := stdOrthonormalBasis ℝ F
  rw [vec_norm e,vec_norm e]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((X.le_opNorm (Y (e i))).trans (mul_le_of_le_one_left (norm_nonneg _) b)) _

omit [MeasurableSpace F] [BorelSpace F] in
theorem vec_right_contraction (X : F →L[ℝ] F) (b : ‖Y‖ ≤ 1) :
    ‖vec (X*Y)‖ ≤ ‖vec X‖ := by
  rw [← vec_adjoint,transpose_mul]
  exact (vec_left_contraction ((adjoint.norm_map Y).le.trans b) _).trans_eq (vec_adjoint X)

theorem wick_two_le (x y : F) :
    (∫ g, ⟪x,g⟫^2*⟪y,g⟫^2 ∂stdGaussian F) ≤ 3*(‖x‖^2*‖y‖^2) := by
  have v := pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) x y) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at v
  rw [wick_two]
  linarith only [v]

theorem map_four_int (X : F →L[ℝ] F) :
    Integrable (fun g => ‖X g‖^4) (stdGaussian F) := by
  refine ((gaussPow 4).const_mul (‖X‖^4)).mono' (by fun_prop) (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm _) _

theorem map_four (X : F →L[ℝ] F) :
    (∫ g, ‖X g‖^4 ∂stdGaussian F) ≤ 3*‖vec X‖^4 := by
  let e := stdOrthonormalBasis ℝ F
  let y (i) := adjoint X (e i)
  have eq (g : F) : ‖X g‖^4 = ∑ i, ∑ j, ⟪y i,g⟫^2*⟪y j,g⟫^2 := by
    simp_rw [← Finset.mul_sum,← Finset.sum_mul,y,adjoint_inner_left,parseval_real]
    ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => wick_two_int _ _))]
  refine (sum_le_sum (fun i _ => ?_)).trans
    (show ∑ i, ∑ j, 3*(‖y i‖^2*‖y j‖^2) ≤ 3*‖vec X‖^4 from ?_)
  · rw [integral_finsetSum _ (fun j _ => wick_two_int _ _)]
    exact sum_le_sum fun j _ => wick_two_le _ _
  · simp_rw [← Finset.mul_sum,← Finset.sum_mul,y,← vec_norm,vec_adjoint]
    exact le_of_eq (by ring)

end Sketch
end BGT.Gap.Power.Rotations
