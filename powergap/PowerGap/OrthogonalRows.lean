/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MixedTurn

/-! Sum of the mixed scores for two families close to orthogonal systems. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B D : E →L[ℝ] E} {x y z : E ⊗[ℝ] E} {U V : Rot E} {r : ℕ}

theorem short_orthogonal_sum {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : Fin r → F) (d : ℝ) (p : ∀ i, ⟪u i,u i⟫ ≤ d)
    (q : ∀ i j, i ≠ j → ⟪u i,u j⟫ = 0) :
    ‖∑ i, u i‖^2 ≤ (r:ℝ)*d := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  have s (i : Fin r) (_ : i ∈ univ) : ⟪u i,∑ j, u j⟫ ≤ d := by
    rw [inner_sum,Finset.sum_eq_single i]
    · exact p i
    · exact fun j _ hj => q i j (Ne.symm hj)
    · simp
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum s

structure OrthogonalRows (U : Fin r → Rot E) (w : Fin r → E ⊗[ℝ] E) : Prop where
  unit : ∀ i, ‖w i‖ ≤ 1
  close : ∀ i, ‖point (U i) - w i‖ ≤ 1/5
  perp : ∀ i j, i ≠ j → ⟪w i,w j⟫ = 0

variable {U' : Fin r → Rot E} {w : Fin r → E ⊗[ℝ] E}

theorem OrthogonalRows.left_cost (h : OrthogonalRows U' w) :
    ‖∑ i, w i ⊗ₜ[ℝ] vec (op (U' i))‖^2 ≤ (r:ℝ)*dR E := by
  refine short_orthogonal_sum (fun i => w i ⊗ₜ[ℝ] vec (op (U' i))) (dR E) ?_ ?_
  · intro i
    rw [inner_tmul,real_inner_self_eq_norm_sq,vec_trace,adj_op_inv,← map_mul op,
      inv_mul_cancel,map_one,realTr_one]
    exact mul_le_of_le_one_left (dR_nonneg _) (pow_le_one₀ (norm_nonneg _) (h.unit i))
  · intro i j ne
    rw [inner_tmul,h.perp i j ne,zero_mul]

theorem OrthogonalRows.right_cost (h : OrthogonalRows U' w) :
    ‖∑ i, vec (rectOp (op (U' i)) (mat (w i)))‖^2 ≤ (r:ℝ)*dR E := by
  apply short_orthogonal_sum
  · intro i
    rw [rectOp_inner,vec_mat,real_inner_self_eq_norm_sq (w i),vec_trace,adj_op_inv,
      ← map_mul op,inv_mul_cancel,map_one,realTr_one]
    exact mul_le_of_le_one_right (dR_nonneg _) (pow_le_one₀ (norm_nonneg _) (h.unit i))
  · intro i j ne
    rw [rectOp_inner,vec_mat,vec_mat,h.perp i j ne,mul_zero]

theorem OrthogonalRows.not_commuting [Nontrivial E] {V' : Fin r → Rot E}
    {z : Fin r → E ⊗[ℝ] E} (h : OrthogonalRows U' w) (k : OrthogonalRows V' z)
    (big : 10*dR E < r) (c : ∀ i j, ce (U' i) (V' j) ≤ 1) : False := by
  let A := ∑ i, w i ⊗ₜ[ℝ] vec (op (U' i))
  let B := ∑ j, vec (rectOp (op (V' j)) (mat (z j)))
  have p : ⟪B,A⟫ ≤ r*dR E := by
    have u : ‖A‖^2 ≤ r*dR E := h.left_cost
    have v : ‖B‖^2 ≤ r*dR E := k.right_cost
    exact (real_inner_le_norm B A).trans (by nlinarith [sq_nonneg (‖B‖-‖A‖)])
  have m : (r:ℝ)*(r*(1/10:ℝ)) ≤ ⟪B,A⟫ := by
    have b (j : Fin r) (_ : j ∈ univ) :
        r*(1/10:ℝ) ≤ ⟪vec (rectOp (op (V' j)) (mat (z j))),A⟫ := by
      unfold A
      rw [inner_sum]
      have a := sum_le_sum (s := (univ : Finset (Fin r)))
        fun i _ => cross_score (c i j) (h.unit i) (h.close i) (k.close j)
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using a
    unfold B
    rw [sum_inner]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum b
  have rp : (0:ℝ) < r := lt_trans (by have := dR_pos (E := E); positivity) big
  linarith [mul_lt_mul_of_pos_left big rp]

end Sketch
end BGT.Gap.Power.Rotations
