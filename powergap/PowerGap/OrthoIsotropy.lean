/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GaussianScale

/-! The untilted second moment, averaged over any orthonormal basis, is exactly scalar. The tilted second moment pays for its deviation through the penalty. -/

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

omit [MeasurableSpace F] [BorelSpace F] in
theorem basis_dyads : ∑ i, dyad (e i) = vec (1 : F →L[ℝ] F) := by
  apply mat_injective
  rw [map_sum,mat_vec]
  ext v
  rw [_root_.sum_apply]
  simp only [dyad,mat_pure,InnerProductSpace.rankOne_apply]
  exact e.sum_repr' v

omit [MeasurableSpace F] [BorelSpace F] in
theorem rotated_dyads (U : Rot F) :
    ∑ i, dyad (U (e i)) = vec (1 : F →L[ℝ] F) := by
  simpa only [OrthonormalBasis.map_apply] using basis_dyads (e.map U)

omit [MeasurableSpace F] [BorelSpace F] in
theorem basis_moment (ν : Law F) : ∑ i, second ν (e i) = vec (1 : F →L[ℝ] F) := by
  unfold second Law.mean
  rw [sum_comm]
  simp only [← Finset.smul_sum,rotated_dyads,← sum_smul,ν.total,one_smul]

omit [MeasurableSpace F] [BorelSpace F] in
theorem basis_prior (ν : Law F) (M : F ⊗[ℝ] F) :
    (univ.expect fun i => ⟪second ν (e i),M⟫) =
      ⟪vec (1 : F →L[ℝ] F),M⟫ / dR F := by
  refine (vAvg_inner (fun i => second ν (e i)) M).symm.trans ?_
  rw [vAvg,basis_moment,dR,finrank_eq_card_basis e.toBasis]
  exact (real_inner_smul_left _ _ _).trans (div_eq_inv_mul _ _).symm

variable [Nontrivial F]

theorem interim_upper (ν : Law F) (lp : 0 < L) (p : ‖x‖ ≤ 1) (M : F ⊗[ℝ] F) :
    ⟪interim ν L x M,M⟫ ≤ ⟪second ν x,M⟫ + 2*dR F := by
  rw [interim_inner ν lp p]
  have a : Integrable (fun g : F => 2*‖g‖) (stdGaussian F) := gaussNorm.const_mul _
  refine (integral_mono ((matrix_int ν lp p M).inner_const M)
    ((integrable_const ⟪second ν x,M⟫).add a) (fun g => ?_)).trans ?_
  · exact (utility_advantage ν lp p (reward L g) M).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (reward_le lp g) (by norm_num)))
  · simp only [Pi.add_apply,integral_add (integrable_const _) a,
      integral_const,probReal_univ,one_smul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left gaussNorm_le (by norm_num))

theorem mixture_upper [Nonempty I] (ν : Law F) (lp : 0 < L) (M : F ⊗[ℝ] F) :
    ⟪mixture e ν L M,M⟫ ≤ ⟪vec (1 : F →L[ℝ] F),M⟫ / dR F + 2*dR F := by
  rw [mixture,vAvg_inner,← basis_prior e ν]
  have v := expect_le_expect (s := univ) (fun i _ =>
    interim_upper ν lp (e.orthonormal.norm_eq_one i).le M)
  rw [expect_add_distrib,Fintype.expect_const] at v
  exact v

end Sketch
end BGT.Gap.Power.Rotations
