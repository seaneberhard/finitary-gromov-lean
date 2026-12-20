/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlanePolar
public import PowerGap.RestrictedTrace

/-! Unnormalized traces change by at most the codimension plus the rank times the operator error. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U V W X Y : Rot E} {A B F M J K : E →L[ℝ] E}
  {P Q : Submodule ℝ E} {x : E} {δ ε η θ a ρ g : ℝ} {m l r j k n H : ℕ}
  {C D S T : Finset (Rot E)} {u v : ℂ}

theorem trace_compression (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    realTr (A*P.starProjection) = realTr (compress P A) := by
  exact realTr_rect (A.comp P.subtypeL) P.orthogonalProjectionOnto

theorem trace_complement (P : Submodule ℝ E) (A : E →L[ℝ] E) :
    realTr A = realTr (compress P A) + realTr (compress Pᗮ A) := by
  rw [← trace_compression,← trace_compression,← map_add,← mul_add,
    show Pᗮ.starProjection = 1-P.starProjection from P.starProjection_orthogonal,
    add_sub_cancel,mul_one]

variable {Y₀ : Rot P}

theorem shadows_compress (a : Shadows P.subtypeₗᵢ U Y₀ ε) (nn : 0 ≤ ε) :
    ‖compress P (op U) - op Y₀‖ ≤ ε := by
  apply opNorm_le_bound _ nn
  intro v
  rw [sub_apply,op_apply,← norm_coe,Submodule.coe_sub,coe_compress,
    ← starProjection_mem_subspace_eq_self (Y₀ v),← map_sub]
  exact (P.norm_starProjection_apply_le _).trans (a v)

theorem shadows_trace (a : Shadows P.subtypeₗᵢ U Y₀ ε) (nn : 0 ≤ ε) :
    |realTr (op U)-realTr (op Y₀)| ≤ dR P*ε + dR Pᗮ := by
  rw [trace_complement P,add_sub_right_comm,← map_sub]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (realTr_bound _).trans (mul_le_mul_of_nonneg_left
      (shadows_compress a nn) (dR_nonneg _))
  exact (realTr_bound _).trans (mul_le_of_le_one_right (dR_nonneg _)
    ((compress_le Pᗮ _).trans (norm_op U)))

end Sketch
end BGT.Gap.Power.Rotations
