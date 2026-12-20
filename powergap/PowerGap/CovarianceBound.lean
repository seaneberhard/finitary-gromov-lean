/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Covariance

/-! A common covariance bound for the transverse residuals, averaged over the chosen input basis. The constant is eight with clipping at the root mean square radius. -/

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
  {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ F)

variable [Nonempty I]

variable [Nontrivial F]

theorem residual_upper (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F)
    (unit : ‖z‖ = 1) :
    ⟪moment (transverse ν L x M),dyad z⟫ ≤
      2*⟪interim ν L x M,dyad z⟫ + 2/dR F := by
  rw [moment_eq (transverse_cont ν lp p M) (transverse_le ν L p M),
    interim_inner ν lp p]
  have a : Integrable (fun g => 2*⟪matrixAt ν L x M g,dyad z⟫) (stdGaussian F) :=
    ((matrix_int ν lp p M).inner_const (dyad z)).const_mul _
  have b : Integrable (fun g => 2*(⟪z,g⟫^2/dR F)) (stdGaussian F) :=
    ((gauss_coord_int z).div_const _).const_mul _
  refine (integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _))
    (a.add b) (.of_forall (fun g => transverse_sq ν L p M g z))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add a b,integral_const_mul,integral_const_mul,integral_div,gauss_sq,
    unit,one_pow,← mul_div_assoc,mul_one]

theorem residual_global (lp : 0 < L) (large : dR F^3 ≤ L) (fix : correction e ν L M = M)
    (unit : ‖z‖ = 1) :
    (univ.expect fun i => ⟪moment (transverse ν L (e i) M),dyad z⟫) ≤ 8/dR F := by
  have h := expect_le_expect (s := univ) (fun i _ =>
    residual_upper ν lp (e.orthonormal.norm_eq_one i).le M unit)
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect] at h
  have w := mixture_axis e lp large fix unit
  rw [mixture,vAvg_inner] at w
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 2))
    le_rfl).trans_eq ?_)
  ring

theorem residual_subspace (lp : 0 < L) (large : dR F^3 ≤ L) (fix : correction e ν L M = M)
    (Q : Submodule ℝ F) :
    (univ.expect fun i =>
      ∫ g, ‖Q.starProjection (transverse ν L (e i) M g)‖^2 ∂stdGaussian F) ≤
      (finrank ℝ Q:ℝ)*(8/dR F) := by
  let j := stdOrthonormalBasis ℝ Q
  have y (i : I) :
      (∫ g, ‖Q.starProjection (transverse ν L (e i) M g)‖^2 ∂stdGaussian F) =
        ∑ k, ⟪moment (transverse ν L (e i) M),dyad (j k : F)⟫ := by
    let f := transverse ν L (e i) M
    have p := (e.orthonormal.norm_eq_one i).le
    have m := transverse_cont ν lp p M
    have n := transverse_le ν L p M
    have t (k) : Integrable (fun g => ⟪f g,(j k : F)⟫^2) (stdGaussian F) := by
      have v : ‖(j k:F)‖ ≤ 1 := (j.orthonormal.norm_eq_one _).le
      refine unit_integrable (c := 1) ((m.inner continuous_const).pow 2).aestronglyMeasurable ?_
      intro g
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) ((inner_estimate _ v).trans (n g))
    simp_rw [moment_eq m n]
    rw [← integral_finsetSum univ (fun k _ => t k)]
    refine integral_congr_ae (.of_forall fun g => ?_)
    change ‖Q.orthogonalProjectionOnto (f g)‖^2 = _
    rw [← parseval_real j]
    apply sum_congr rfl
    intro k _
    rw [← Q.adjoint_subtypeL,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
    rfl
  simp_rw [y]
  rw [expect_sum_comm]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun k _ =>
      residual_global e lp large fix (z := (j k : F)) (j.orthonormal.norm_eq_one k)))

end Sketch
end BGT.Gap.Power.Rotations
