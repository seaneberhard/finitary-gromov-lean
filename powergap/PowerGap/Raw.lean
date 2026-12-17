/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SampleMean

/-! Turning vector-valued coordinates into tensors, and their row covariances into positive operators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct

variable {X E F : Type} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def pack (b : OrthonormalBasis X ℝ F) (v : X → E) := ∑ x, v x ⊗ₜ[ℝ] b x

theorem pack_at (b : OrthonormalBasis X ℝ F) (v : X → E) (x : X) :
    mat (pack b v) (b x) = v x := by
  classical
  rw [pack,map_sum,_root_.sum_apply]
  simp only [mat_pure,InnerProductSpace.rankOne_apply]
  rw [sum_eq_single_of_mem x (mem_univ x)]
  · rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,one_smul]
  exact fun y _ h => by rw [b.orthonormal.2 h,zero_smul]

theorem pack_inner (b : OrthonormalBasis X ℝ F) (v w : X → E) :
    ⟪pack b v,pack b w⟫ = ∑ x, ⟪v x,w x⟫ := by
  rw [pair_inner b]
  simp only [pack_at]

theorem pack_norm (b : OrthonormalBasis X ℝ F) (v : X → E) :
    ‖pack b v‖^2 = ∑ x, ‖v x‖^2 := by
  rw [pair_norm b]
  simp only [pack_at]

theorem pack_cov (b : OrthonormalBasis X ℝ F) (v : X → E) :
    marginal (pack b v) = mat (raw v) := by
  ext x
  change mat (pack b v) (adjoint (mat (pack b v)) x) = _
  rw [← b.sum_repr' (adjoint (mat (pack b v)) x)]
  rw [map_sum,raw,map_sum,_root_.sum_apply]
  simp only [map_smul,adjoint_inner_right,pack_at,mat_pure,InnerProductSpace.rankOne_apply]

theorem raw_inner (v : X → E) (T : E ⊗[ℝ] E) :
    ⟪T,raw v⟫ = ∑ x, ⟪mat T (v x),v x⟫ := by
  simp only [raw,inner_sum,mat_inner]

theorem raw_symm (v : X → E) : (mat (raw v)).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪mat (raw v) x,y⟫ = ⟪x,mat (raw v) y⟫
  rw [real_inner_comm _ x,mat_inner,mat_inner]
  simp only [raw,sum_inner,inner_tmul,mul_comm]

theorem raw_trace (v : X → E) :
    ⟪vec (1 : E →L[ℝ] E),raw v⟫ = ∑ x, ‖v x‖^2 := by
  rw [raw_inner,mat_vec]
  simp

theorem raw_sq (v : X → E) :
    ‖raw v‖^2 ≤ ‖mat (raw v)‖ * ∑ x, ‖v x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,raw_inner,mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((mat _).le_opNorm _) (norm_nonneg _))

end Sketch
end BGT.Gap.Power.Rotations
