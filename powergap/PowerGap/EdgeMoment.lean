/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CornerProjection
public import PowerGap.SmallProjection
public import PowerGap.AdAverage

/-! One short trace tail controls conjugation restricted to exceptional rows and columns. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule TensorProduct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Submodule ℝ E} {A B J K : E →L[ℝ] E}
  {X Y Z : E ⊗[ℝ] E} {V W U : Rot E}
  {H T : Submodule ℝ (E ⊗[ℝ] E)} {r s δ ε : ℝ}
  {L l k t e j : ℕ}

variable [Nontrivial E]

theorem proj_trace_size (P : Submodule ℝ E) (V : Rot E) :
    |realTr (P.starProjection * op V)| ≤ dR P := by
  rw [realTr_comm]
  have a := proj_thin P _ (norm_op V)
  rw [tau_eq,abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E)),mul_comm (dR P)] at a
  exact le_of_mul_le_mul_left a (inv_pos.mpr dR_pos)

theorem edge_pair (P : Submodule ℝ E) (V U : Rot E) :
    realTr (adjoint (op (adRot V))*edges P*op (adRot U)) ≤
      2*dR P*|realTr (op (U*V⁻¹))| := by
  let S := op (U*V⁻¹)
  have f : Pᗮ.starProjection = 1-P.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    exact starProjection_orthogonal_val (K := P) x
  rw [mul_assoc,realTr_comm,adj_op_inv,mul_assoc,← map_inv adRot,
    ← map_mul op,← map_mul adRot,edges,sub_mul,one_mul,map_sub,ad_trace,
    ← both_ad,← both_mul,both_trace,f,sub_mul,one_mul,map_sub]
  have b : realTr S * realTr (P.starProjection * S) ≤ |realTr S| * dR P :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (proj_trace_size P _) (abs_nonneg _))
  change realTr S ^ 2 - (realTr S - realTr (P.starProjection * S))^2 ≤ 2*dR P*|realTr S|
  linarith only [b,sq_nonneg (realTr (P.starProjection * S))]

def edgeWeight (V : Rot E) (i j : ℕ) := |realTr (op ((V^j)*(V^i)⁻¹))|

omit [Nontrivial E] in
theorem edge_mirror (V : Rot E) (i j : ℕ) : edgeWeight V i j = edgeWeight V j i := by
  rw [edgeWeight,edgeWeight,← realTr_adj,adj_op_inv,mul_inv_rev,inv_inv]

theorem ShortTail.edge_column (h : ShortTail L J V) (k : ℕ) (l : k ≤ L) :
    ∑ i ∈ range k, edgeWeight V i k ≤ dR E*(1/100) := by
  have t := (sum_le_sum_of_subset_of_nonneg (range_mono l)
    (fun _ _ _ => norm_nonneg _)).trans (show ∑ i ∈ range L, ‖traces J V (i+1)‖ ≤ _ from h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (dR_nonneg E))
  rw [mul_sum,← sum_range_reflect (fun i => dR E*‖traces J V (i+1)‖) k]
  apply sum_le_sum
  intro i hi
  have a : V^k*(V^i)⁻¹ = V^(k-1-i+1) := by
    rw [mul_inv_eq_iff_eq_mul,← pow_add,show k-1-i+1+i=k by have := mem_range.mp hi; omega]
  have p : |tau (op (V^(k-1-i+1)))| ≤ ‖traces J V (k-1-i+1)‖ := by
    rw [traces,← map_pow op]
    exact Complex.abs_re_le_norm (ctau J (op (V^(k-1-i+1))))
  rw [edgeWeight,a]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p (dR_nonneg E))
  rw [tau_eq,abs_mul,abs_of_nonneg (inv_nonneg.mpr (dR_nonneg E)),mul_inv_cancel_left₀ dR_pos.ne']

end Sketch
end BGT.Gap.Power.Rotations
