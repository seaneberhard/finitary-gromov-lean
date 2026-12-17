/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ProbeCell

/-! Trace normalization makes the identity the closest real scalar in Hilbert–Schmidt norm. A small exceptional row space therefore suffices for a global square estimate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap TensorProduct Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : E →L[ℝ] E} {a δ : ℝ}

theorem vec_id_sq : ‖vec (1 : E →L[ℝ] E)‖^2 = finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  rw [vec_norm b]
  simp [b.orthonormal.norm_eq_one]

theorem trace_min (tr : ⟪vec (1 : E →L[ℝ] E),vec D⟫ = finrank ℝ E) (a : ℝ) :
    ‖vec (1-D)‖^2 ≤ ‖vec (D-a • 1)‖^2 := by
  rw [vec_sub,vec_sub,vec_smul,norm_sub_sq_real,norm_sub_sq_real]
  erw [real_inner_smul_right (vec D) (vec (1 : E →L[ℝ] E)) a,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,vec_id_sq,real_inner_comm _ (vec D),tr]
  nlinarith only [mul_nonneg (sq_nonneg (a-1))
    (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))]

theorem norm_pair_sq {F : Type} [NormedAddCommGroup F] (x y : F) :
    ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖x‖-‖y‖)]

theorem project_sq (P : Submodule ℝ E) (Y : E →L[ℝ] E) :
    ‖vec Y‖^2 ≤ 2*finrank ℝ P*‖Y‖^2 + 2*finrank ℝ E*‖Pᗮ.starProjection*Y‖^2 := by
  have split : P.starProjection*Y + Pᗮ.starProjection*Y = Y := by
    rw [show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
      sub_mul,one_mul]
    abel
  have f := pow_le_pow_left₀ (norm_nonneg _) (rows_bound P Y) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at f
  conv => lhs; rw [← split,vec_add]
  refine (norm_pair_sq _ _).trans ?_
  linarith only [f,vec_bound (Pᗮ.starProjection*Y)]

theorem normalized_close (P : Submodule ℝ E)
    (tr : ⟪vec (1 : E →L[ℝ] E),vec D⟫ = finrank ℝ E)
    (fit : ‖D-a • 1‖ ≤ 20)
    (small : ‖Pᗮ.starProjection*(D-a • 1)‖ ≤ δ) :
    ‖vec (1-D)‖^2 ≤ 800*finrank ℝ P + 2*finrank ℝ E*δ^2 := by
  refine (trace_min tr a).trans ((project_sq P _).trans (add_le_add ?_ ?_))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) fit 2)
      (by positivity)).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) small 2) (by positivity)

end Sketch
end BGT.Gap.Power.Rotations
