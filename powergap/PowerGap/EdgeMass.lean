/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.EdgeMoment

/-! Sum the correlations over the two triangles of the Cesàro average. -/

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

theorem ShortTail.edge_pairs (h : ShortTail L J V) (l : k ≤ L) :
    ∑ i ∈ range k, ∑ j ∈ range k, edgeWeight V i j ≤ 2*(k:ℝ)*dR E := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := h.edge_column k (by omega)
    have b : ∑ j ∈ range k, edgeWeight V k j ≤ dR E*(1/100) := by
      exact (sum_congr rfl fun j _ => edge_mirror V k j).le.trans a
    have diag : edgeWeight V k k = dR E := by
      rw [edgeWeight,mul_inv_cancel,map_one,realTr_one,abs_of_nonneg (dR_nonneg E)]
    rw [sum_range_succ,sum_range_succ,diag]
    simp only [sum_range_succ (fun j => edgeWeight V _ j) k,sum_add_distrib,Nat.cast_succ]
    linarith only [a,b,ih (by omega),dR_nonneg E]

theorem edge_sum (P : Submodule ℝ E) (V : Rot E) (L : ℕ) :
    realTr (adjoint (edges P*adSum V L)*(edges P*adSum V L)) ≤
      2*dR P * ∑ i ∈ range L, ∑ j ∈ range L, edgeWeight V i j := by
  rw [transpose_mul,edges_adj,← mul_assoc,mul_assoc _ (edges P) (edges P),edges_sq]
  unfold adSum
  simp only [map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => edge_pair P (V^i) (V^j)

theorem ShortTail.edge_bound (h : ShortTail L J V) (p : 0 < L) (P : Submodule ℝ E) :
    realTr (adjoint (edges P*adAverage V L)*(edges P*adAverage V L)) ≤
      4*dR P*dR E/(L:ℝ) := by
  have sc : edges P * adAverage V L = (L:ℝ)⁻¹ • (edges P * adSum V L) := by
    apply ContinuousLinearMap.ext
    intro z
    exact map_smul (edges P) (L:ℝ)⁻¹ (adSum V L z)
  rw [sc,realTr_scale_square]
  have a := (edge_sum P V L).trans
    (mul_le_mul_of_nonneg_left (h.edge_pairs le_rfl) (by have := dR_nonneg P; positivity))
  refine (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans_eq ?_
  have u : 0 < (L:ℝ) := by positivity
  field_simp
  ring

end Sketch
end BGT.Gap.Power.Rotations
