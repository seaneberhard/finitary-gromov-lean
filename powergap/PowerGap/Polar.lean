/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Matrices

/-! A finite-dimensional real polar factor with a dimension-free error bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- View rotations (of either determinant sign) as bounded operators. -/
def op : (E ≃ₗᵢ[ℝ] E) →* (E →L[ℝ] E) where
  toFun U := U.toLinearIsometry.toContinuousLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

theorem op_apply (U : E ≃ₗᵢ[ℝ] E) (v : E) : op U v = U v := rfl

theorem norm_op (U : E ≃ₗᵢ[ℝ] E) : ‖op U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [op_apply,U.norm_map,one_mul]

/-- The norm of a map diagonal in a pair of orthonormal bases is
bounded by the maximum absolute entry. -/
theorem diagonal_bound {ι : Type} [Fintype ι] (b c : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] E) (a : ι → ℝ) (d : ∀ i, T (b i) = a i • c i)
    {ε : ℝ} (pos : 0 ≤ ε) (bound : ∀ i, 0 ≤ a i ∧ a i ≤ ε) : ‖T‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ pos
  intro v
  have eq : T v = ∑ i, (⟪b i, v⟫ * a i) • c i := by
    calc
      T v = T (∑ i, ⟪b i, v⟫ • b i) := by rw [b.sum_repr']
      _ = _ := by simp only [map_sum,map_smul,d,smul_smul]
  have q : ‖T v‖^2 ≤ (ε * ‖v‖)^2 := by
    rw [← c.sum_sq_inner_right,mul_pow,← b.sum_sq_inner_right,Finset.mul_sum,eq]
    refine sum_le_sum fun i _ => ?_
    rw [c.orthonormal.inner_right_fintype (fun j => ⟪b j,v⟫ * a j),mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (bound i).1 (bound i).2 2) (sq_nonneg _)
  exact le_of_sq_le_sq q (by positivity)

variable [FiniteDimensional ℝ E]

/-- Normalize the images of a singular vector basis, using the
strict lower bound to exclude a kernel. This also works in rank zero. -/
theorem polar (T : E →L[ℝ] E) {ε : ℝ} (pos : 0 ≤ ε) (small : ε < 1)
    (upper : ‖T‖ ≤ 1) (lower : ∀ v : E, (1-ε)*‖v‖ ≤ ‖T v‖) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ‖op U - T‖ ≤ ε := by
  let D := (ContinuousLinearMap.adjoint T * T).toLinearMap
  have symm : D.IsSymmetric := by
    intro x y
    change ⟪(ContinuousLinearMap.adjoint T) (T x),y⟫ =
      ⟪x,(ContinuousLinearMap.adjoint T) (T y)⟫
    rw [T.adjoint_inner_left,T.adjoint_inner_right]
  let b := symm.eigenvectorBasis (n := finrank ℝ E) rfl
  let w := fun i => ‖T (b i)‖
  have bounds (i) : 1-ε ≤ w i ∧ w i ≤ 1 := by
    have lo := lower (b i)
    have hi := T.le_opNorm (b i)
    rw [b.orthonormal.norm_eq_one,mul_one] at lo hi
    exact ⟨lo, hi.trans upper⟩
  have wp (i) : 0 < w i := lt_of_lt_of_le (sub_pos.mpr small) (bounds i).1
  let u := fun i => (w i)⁻¹ • T (b i)
  have orth : Orthonormal ℝ u := by
    constructor
    · intro i
      dsimp only [u]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (wp i).le)]
      exact inv_mul_cancel₀ (wp i).ne'
    · intro i j ne
      dsimp only [u]
      rw [inner_smul_left,inner_smul_right,← T.adjoint_inner_right]
      have eig : (ContinuousLinearMap.adjoint T) (T (b j)) =
          (↑(symm.eigenvalues rfl j) : ℝ) • b j :=
        symm.apply_eigenvectorBasis rfl j
      rw [eig,inner_smul_right,b.orthonormal.inner_eq_zero ne]
      simp
  have span := orth.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
  let c := OrthonormalBasis.mk orth span.ge
  have scaled (i) : T (b i) = w i • c i := by
    dsimp only [c]
    rw [OrthonormalBasis.coe_mk]
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ (wp i).ne',one_smul]
  let U := b.equiv c (Equiv.refl _)
  refine ⟨U,diagonal_bound b c _ (fun i => 1 - w i) ?_ pos ?_⟩
  · intro i
    rw [sub_apply,op_apply,scaled,sub_smul,one_smul]
    exact congrArg (fun x => x - w i • c i) (b.equiv_apply_basis c (Equiv.refl _) i)
  intro i
  exact ⟨sub_nonneg.mpr (bounds i).2,sub_le_comm.mp (bounds i).1⟩

end BGT.Gap.Power.Rotations
