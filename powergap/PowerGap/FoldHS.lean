/- Growth project. 27 December 2026. Apache-2.0. -/
module
public import PowerGap.LocalMetric
public import PowerGap.Marginal
public import PowerGap.DiagonalOps

/-! The Frobenius distance of a commutator pair admits a nearly log-convex
lower bound on every sufficiently small operator ball. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations.Digits
open Finset Real Module ContinuousLinearMap TensorProduct InnerProductSpace Sketch
open scoped Pointwise RealInnerProductSpace commutatorElement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r ε : ℝ} {U V X : Rot E}

omit [FiniteDimensional ℝ E] in
theorem difference_bound (T : E ≃ₗᵢ[ℝ] E) (x y : E)
    (h : ‖T x - x - y‖ ≤ ε * ‖T x - x‖) :
    (1-ε) * ‖T x-x‖^2 ≤ ‖T y-y‖ * ‖x‖ := by
  have hi : ⟪y, T x-x⟫ ≤ ‖T y-y‖ * ‖x‖ := by
    have e : ⟪y,T x-x⟫ = ⟪y-T y,T x⟫ := by
      rw [inner_sub_right, inner_sub_left, T.inner_map_map]
    rw [e, norm_sub_rev (T y) y, ← T.norm_map x]
    exact real_inner_le_norm _ _
  have h' := (real_inner_le_norm (T x-x-y) (T x-x)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h'
  linarith only [h',hi]

theorem hs_adj (A : E →L[ℝ] E) : ‖vec (adjoint A)‖ = ‖vec A‖ := by
  rw [← mat_vec A, ← mat_swap, vec_mat, vec_mat]
  exact (commIsometry ℝ E E).norm_map _

theorem hs_l (A B : E →L[ℝ] E) : ‖vec (A*B)‖ ≤ ‖A‖*‖vec B‖ := by
  let e := stdOrthonormalBasis ℝ E
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, vec_norm e, vec_norm e, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (B (e i))) _

theorem hs_r (A B : E →L[ℝ] E) : ‖vec (A*B)‖ ≤ ‖vec A‖*‖B‖ := by
  rw [← hs_adj, transpose_mul, mul_comm ‖vec A‖]
  exact (hs_l _ _).trans_eq (by rw [adjoint.norm_map, hs_adj])

theorem hs_left (U : Rot E) (A : E →L[ℝ] E) : ‖vec (op U * A)‖ = ‖vec A‖ := by
  have aux (V : Rot E) (B : E →L[ℝ] E) : ‖vec (op V * B)‖ ≤ ‖vec B‖ :=
    (hs_l _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_op V))
  refine le_antisymm (aux _ _) ?_
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] using
    aux U⁻¹ (op U*A)

theorem hs_right (A : E →L[ℝ] E) (V : Rot E) : ‖vec (A*op V)‖ = ‖vec A‖ := by
  have aux (B : E →L[ℝ] E) (U : Rot E) : ‖vec (B * op U)‖ ≤ ‖vec B‖ :=
    (hs_r _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_op U))
  refine le_antisymm (aux _ _) ?_
  simpa only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using
    aux (A*op V) V⁻¹

theorem hs_error (A : E →L[ℝ] E) (u : ud U 1 ≤ 2*r) (v : ud V 1 ≤ 2*r) :
    ‖vec A - vec (op U*A*op V⁻¹)‖ ≤ 4*r*‖vec A‖ := by
  have uu : ‖1 - op U‖ ≤ 2*r := by
    simpa only [ud, map_one, norm_sub_rev (op U) 1] using u
  have vv : ‖1 - op V⁻¹‖ ≤ 2*r := by
    have hv : ud 1 V⁻¹ ≤ 2*r := by
      rw [← ud.inv, inv_one, inv_inv, ud.symm]
      exact v
    simpa only [ud, map_one] using hv
  apply (norm_sub_le_norm_sub_add_norm_sub _ (vec (op U*A)) _).trans
  have l : ‖vec A - vec (op U*A)‖ ≤ 2*r*‖vec A‖ := by
    rw [← vec_sub, show A - op U*A = (1-op U)*A by rw [sub_mul, one_mul]]
    exact (hs_l _ _).trans (mul_le_mul_of_nonneg_right uu (norm_nonneg _))
  have r' : ‖vec (op U*A) - vec (op U*A*op V⁻¹)‖ ≤ ‖vec A‖*(2*r) := by
    rw [← vec_sub, show op U*A - op U*A*op V⁻¹ = (op U*A)*(1-op V⁻¹) by
      rw [mul_sub, mul_one]]
    refine (hs_r _ _).trans ?_
    rw [hs_left]
    exact mul_le_mul_of_nonneg_left vv (norm_nonneg _)
  exact (add_le_add l r').trans_eq (by ring)

def hs (U V : Rot E) := ‖vec (op V - op U)‖

def rel (U V : Rot E) := op (U⁻¹*V) - 1

def comm (X U : Rot E) := ⁅X,U⁆

theorem hs_shift (W U V : Rot E) : hs (W*U) (W*V) = hs U V := by
  simp only [hs, map_mul, ← mul_sub, hs_left]

theorem hs_rel (U V : Rot E) : hs U V = ‖vec (rel U V)‖ := by
  rw [← hs_shift U⁻¹, inv_mul_cancel]
  simp only [hs, rel, map_one]

theorem hs_op (U V : Rot E) : ud U V ≤ hs U V := by
  have h := mat_op (vec (op V - op U))
  rw [mat_vec, norm_sub_rev (op V) (op U)] at h
  exact h

theorem hs_upper (U V : Rot E) : hs U V ≤ √(finrank ℝ E:ℝ) * ud U V := by
  rw [ud.symm]
  exact vec_small le_rfl

omit [FiniteDimensional ℝ E] in
theorem rel_eq (X U V : Rot E) :
    rel (comm X U) (comm X V) = op U * (act X (rel U V) - rel U V) * op V⁻¹ := by
  have e : (comm X U)⁻¹ * comm X V = U * (X * (U⁻¹*V) * X⁻¹) * V⁻¹ := by
    unfold comm
    rw [commutatorElement_def, commutatorElement_def]
    group
  unfold rel act
  rw [e]
  simp only [mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one,
    mul_inv_cancel_left, sub_sub_sub_cancel_right]

theorem vec_act (X : Rot E) (A : E →L[ℝ] E) :
    vec (act X A) = congrIsometry X X (vec A) := by
  apply mat_injective
  rw [mat_vec, mat_act, mat_vec]

theorem hs_comm (X U V : Rot E) :
    hs (comm X U) (comm X V) = ‖vec (act X (rel U V) - rel U V)‖ := by
  rw [hs_rel, rel_eq, hs_right, hs_left]

theorem hs_after (X W U V : Rot E) :
    hs (comm X (W*U)) (comm X (W*V)) = hs (comm X U) (comm X V) := by
  rw [hs_comm, hs_comm X U]
  simp only [rel, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem hs_convex (X : Rot E) (u : ud U 1 ≤ 2*r) (v : ud V 1 ≤ 2*r) :
    (1-4*r) * hs (comm X U) (comm X V)^2 ≤
      hs (comm X (comm X U)) (comm X (comm X V)) * hs U V := by
  rw [hs_comm X (comm X U), hs_comm X U, hs_rel U V]
  simp only [vec_sub, vec_act]
  apply difference_bound
  rw [← vec_act, ← vec_sub, rel_eq]
  exact hs_error _ u v

end BGT.Gap.Power.Rotations.Digits
