/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.AngleFilter
public import PowerGap.SpectralSpread

/-! Testing a diagonal operator against a contraction in the complex scalar trace. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V : Rot E} {X Y J K : E →L[ℝ] E}
  {A : Type} [Fintype A] {b : OrthonormalBasis A ℝ E} {z : A → ℝ}

omit [FiniteDimensional ℝ E] in
theorem diagonal_realTr (Y : E →L[ℝ] E) (d : ∀ i, X (b i) = z i • b i) :
    |realTr (Y*X)| ≤ ‖Y‖ * ∑ i, |z i| := by
  rw [realTr_basis b,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  change |⟪Y (X (b i)),b i⟫| ≤ _
  rw [d,map_smul,real_inner_smul_left,abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  have e := Y.le_opNorm (b i)
  rw [b.orthonormal.norm_eq_one,mul_one] at e ⊢
  exact e

variable [Nontrivial E]

theorem mixed_diagonal (p : ScalarList J K)
    (V : Rot E) (d : ∀ i, X (b i) = z i • b i) :
    dR E * ‖ctau J (X * op V)‖ ≤ ∑ i, |z i| := by
  let Z := X * op V
  let T := adjoint (scaleMatrix J (ctau J Z))
  have u : ‖op V * T‖ ≤ ‖ctau J Z‖ := by
    apply (norm_mul_le _ _).trans
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_op _)).trans ?_
    unfold T
    rw [adjoint.norm_map]
    exact scale_bound (scalar_cases p).1 _
  have e := diagonal_realTr (op V*T) d
  rw [mul_assoc,realTr_comm,mul_assoc] at e
  have y : realTr (T*Z) = dR E * ‖ctau J Z‖^2 := by
    rw [← trace_pairing,tau_eq,mul_inv_cancel_left₀ (dR_pos (E := E)).ne']
  change |realTr (T*Z)| ≤ _ at e
  rw [y] at e
  change dR E * ‖ctau J Z‖ ≤ _
  rcases eq_or_ne ‖ctau J Z‖ 0 with h|h
  · rw [h,mul_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have w := (le_abs_self _).trans (e.trans (mul_le_mul_of_nonneg_right u
    (sum_nonneg fun _ _ => abs_nonneg _)))
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  linarith only [w]

theorem ctau_mul_cos (p : ScalarList J K) (U : Rot E) (c : ℝ) :
    ctau J ((cosOp U - c • 1)*op U) = (1+rotTrace J (U*U))/2 - c*rotTrace J U := by
  have j : adjoint J = -J := by
    rcases (scalar_cases p).1 with e|e
    · simp [e]
    · exact e.1
  have w : op U⁻¹*op U = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  rw [sub_mul,smul_mul_assoc,one_mul,ctau_sub,cosOp,smul_mul_assoc,add_mul,w,
    ← ctau_one j]
  simp only [rotTrace,map_mul]
  apply Complex.ext
  · simp [ctau_re,map_add,map_smul,smul_eq_mul]
    ring
  · simp [ctau_im,map_add,map_smul,smul_eq_mul,mul_add]
    ring

theorem cosine_square_mean (U : Rot E) :
    ∑ i, (angleValues U i)^2 = dR E*((1+tau (op (U*U)))/2) := by
  let b := angleBasis U
  have e : tau (cosOp (U^2)) = (dR E)⁻¹ * ∑ i, (2*(angleValues U i)^2-1) := by
    rw [tau_eq,realTr_basis b]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold b
    rw [cosOp_eval (angle_diag U),real_inner_smul_left]
    simp [turnCos,(angleBasis U).orthonormal.norm_eq_one]
    ring
  rw [cosOp_trace,sq,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← div_eq_inv_mul,eq_div_iff (dR_pos (E := E)).ne'] at e
  unfold dR at *
  linarith only [e]

end Sketch
end BGT.Gap.Power.Rotations
