/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.CorrectUnit

/-! Compression to a subspace commutes with multiplication on either side by any operator commuting with the projection. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P : Submodule ℝ E} {J K T : E →L[ℝ] E}

def compress (P : Submodule ℝ E) (T : E →L[ℝ] E) : P →L[ℝ] P :=
  P.orthogonalProjectionOnto.comp (T.comp P.subtypeL)

theorem coe_compress (P : Submodule ℝ E) (T : E →L[ℝ] E) (v : P) :
    (compress P T v : E) = P.starProjection (T v) := rfl

theorem compress_le (P : Submodule ℝ E) (T : E →L[ℝ] E) : ‖compress P T‖ ≤ ‖T‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← norm_coe,coe_compress]
  exact (P.starProjection.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le).trans (T.le_opNorm v))

theorem compress_neg (P : Submodule ℝ E) (T : E →L[ℝ] E) :
    compress P (-T) = -compress P T := by
  ext v
  simp [compress]

theorem compress_sub (P : Submodule ℝ E) (T K : E →L[ℝ] E) :
    compress P (T-K) = compress P T - compress P K := by
  ext v
  simp [compress]

theorem compress_adj (P : Submodule ℝ E) (T : E →L[ℝ] E) :
    adjoint (compress P T) = compress P (adjoint T) := by
  rw [compress,adjoint_comp,adjoint_comp,← P.adjoint_subtypeL,adjoint_adjoint,
    P.adjoint_subtypeL]
  rfl

theorem compress_on (P : Submodule ℝ E) : compress P P.starProjection = 1 := by
  ext v
  rw [coe_compress,starProjection_mem_subspace_eq_self,starProjection_mem_subspace_eq_self]
  rfl

theorem compress_one (P : Submodule ℝ E) : compress P 1 = 1 := by
  ext v
  exact starProjection_mem_subspace_eq_self v

theorem compress_mul (P : Submodule ℝ E) (T J : E →L[ℝ] E) :
    compress P T*compress P J = compress P (T*P.starProjection*J) := by
  ext v
  rfl

theorem compress_left (a : P.starProjection*J = J*P.starProjection) (T : E →L[ℝ] E) :
    compress P J * compress P T = compress P (J*T) := by
  rw [compress_mul,← a,mul_assoc]
  have h : P.starProjection*P.starProjection = P.starProjection := by
    ext v
    exact starProjection_mem_subspace_eq_self (P.orthogonalProjectionOnto v)
  calc
    _ = compress P P.starProjection * compress P (J*T) := by rw [compress_mul,h]
    _ = _ := by rw [compress_on,one_mul]

theorem compress_right (a : P.starProjection*J = J*P.starProjection) (T : E →L[ℝ] E) :
    compress P T * compress P J = compress P (T*J) := by
  rw [compress_mul,mul_assoc,a,← mul_assoc]
  ext v
  change P.starProjection ((T*J) (P.starProjection (v : E))) = _
  rw [starProjection_mem_subspace_eq_self]
  rfl

theorem compress_comm (a : P.starProjection*J = J*P.starProjection) (T : E →L[ℝ] E) :
    ‖compress P J * compress P T - compress P T * compress P J‖ ≤ ‖J*T-T*J‖ := by
  rw [compress_left a,compress_right a,← compress_sub]
  exact compress_le P _

theorem ComplexOn.restrict (j : ComplexOn P J) : Imaginary (compress P J) := by
  constructor
  · rw [compress_adj,j.skew,compress_neg]
  rw [compress_mul,j.supp,j.square,compress_neg,compress_on]

theorem Imaginary.restrict (j : Imaginary J) (a : P.starProjection*J = J*P.starProjection) :
    Imaginary (compress P J) := by
  constructor
  · rw [compress_adj,j.skew,compress_neg]
  rw [compress_left a,j.square,compress_neg,compress_one]

theorem compress_anti (a : P.starProjection*J = J*P.starProjection) (h : K*J = -(J*K)) :
    compress P K * compress P J = -(compress P J * compress P K) := by
  rw [compress_left a,compress_right a,h,compress_neg]

end BGT.Gap.Power.Rotations
