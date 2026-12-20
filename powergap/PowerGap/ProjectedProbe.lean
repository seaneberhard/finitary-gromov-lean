/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RadialField
public import PowerGap.ProbeError

/-! Test a projected field with a skew matrix compressed to the same subspace. The remainder factors through the removed directions on the input side. -/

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

theorem boost_probe (big : 6000001 ≤ t) (c : Continuous f) (w : ∀ g, ‖f g‖ ≤ 1)
    (X : F →L[ℝ] F) :
    probeSq (boosted t f) X ≤ power t 12880 * probeSq f X := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((probe_int c w X).const_mul (power t 12880))
    (.of_forall fun g => boost_axis big f g (X g))).trans_eq (integral_const_mul _ _)

theorem probe_vec (w : ∀ g, ‖f g‖ ≤ 1) (X : F →L[ℝ] F) :
    probeSq f X ≤ ‖vec X‖^2 := by
  let e := stdOrthonormalBasis ℝ F
  let y (i) := adjoint X (e i)
  have p (g : F) : ⟪f g,X g⟫^2 ≤ ∑ i, ⟪y i,g⟫^2 := by
    simp_rw [y,adjoint_inner_left,parseval_real]
    rw [real_inner_comm,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (inner_estimate _ (w g)) _
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_finsetSum _ fun i _ => gauss_coord_int (y i))
    (.of_forall p)).trans_eq ?_
  rw [integral_finsetSum _ fun i _ => gauss_coord_int (y i)]
  simp_rw [gauss_sq,y,← vec_norm,vec_adjoint]

theorem projected_scalar (w : ∀ g, ‖f g‖ ≤ 1) (Q : Submodule ℝ F) (s : ℝ) :
    probeSq (projected Q f) (s • 1) ≤ s^2 * (finrank ℝ Q:ℝ) := by
  have e : probeSq (projected Q f) 1 = probeSq f Q.starProjection := by
    simp only [probeSq,projected,inner_starProjection_left_eq_right]
    rfl
  rw [probe_smul,e]
  refine mul_le_mul_of_nonneg_left ((probe_vec w _).trans ?_) (sq_nonneg _)
  let b := stdOrthonormalBasis ℝ Q
  have p := rows_sq Q b 1
  rw [mul_one] at p
  rw [p]
  rw [show adjoint (1:F →L[ℝ] F) = 1 from adjoint_id]
  change (∑ i, ‖(b i : F)‖^2) ≤ _
  simp [norm_coe,b.orthonormal.norm_eq_one]

theorem projected_skew_bound (Q : Submodule ℝ F) (c : Continuous f) (w : ∀ g, ‖f g‖ ≤ 1)
    (X : F →L[ℝ] F) :
    probeSq (projected Qᗮ f) X ≤ 2*(probeSq f (Qᗮ.starProjection*(X*Qᗮ.starProjection))+
      probeSq (projected Qᗮ f) (X*Q.starProjection)) := by
  have h := probe_add (projected_cont Qᗮ c) (projected_le Qᗮ w)
    (X*Qᗮ.starProjection) (X*Q.starProjection)
  have e : X*Qᗮ.starProjection+X*Q.starProjection = X := by
    rw [show Qᗮ.starProjection = 1-Q.starProjection from Q.starProjection_orthogonal,mul_sub,mul_one,sub_add_cancel]
  rw [e] at h
  have a : probeSq (projected Qᗮ f) (X*Qᗮ.starProjection) =
      probeSq f (Qᗮ.starProjection*(X*Qᗮ.starProjection)) := by
    simp only [probeSq,projected,inner_starProjection_left_eq_right]
    rfl
  rwa [a] at h

omit [MeasurableSpace F] [BorelSpace F] in
theorem compress_skew_op (Q : Submodule ℝ F) (sk : adjoint X = -X) :
    adjoint (Q.starProjection*(X*Q.starProjection)) = -(Q.starProjection*(X*Q.starProjection)) ∧
    ‖Q.starProjection*(X*Q.starProjection)‖ ≤ ‖X‖ := by
  constructor
  · rw [transpose_mul,transpose_mul,proj_adj,sk,mul_neg,neg_mul,mul_assoc]
  · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      Q.starProjection_norm_le).trans ?_)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) Q.starProjection_norm_le)

end Sketch
end BGT.Gap.Power.Rotations
