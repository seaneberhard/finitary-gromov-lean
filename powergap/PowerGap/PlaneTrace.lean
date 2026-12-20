/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.PlanePolar
public import PowerGap.KernelNear
public import PowerGap.LocalQuadratic

/-! Comparison of short words on the plane with their preimages in the original space. -/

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

variable {L L' L'' : Rot P}

theorem shadows_unit (w : Shadows P.subtypeₗᵢ U L δ)
    (bound : ‖(op U-1)*P.starProjection‖ ≤ ε)
    (nn : 0 ≤ δ) (e : 0 ≤ ε) : ud L 1 ≤ δ+ε := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply,map_one,one_apply_eq_self,op_apply,← P.subtypeₗᵢ.norm_map,
    map_sub,add_mul]
  have h := (((op U-1)*P.starProjection).le_opNorm (v:E)).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  rw [mul_apply_eq_comp,starProjection_mem_subspace_eq_self] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (v:E)) _).trans
    (add_le_add ?_ h)
  rw [norm_sub_rev]
  exact w v

theorem shadows_on (w : Shadows P.subtypeₗᵢ U L δ)
    (bound : ud L 1 ≤ ε) (rank : finrank ℝ Pᗮ ≤ r) :
    NearOn U 1 r (δ+ε) := by
  refine ⟨Pᗮ,rank,?_⟩
  intro x h
  rw [orthogonal_orthogonal] at h
  let v : P := ⟨x,h⟩
  have f := ((op L-op (1:Rot P)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  rw [sub_apply,map_one,one_apply_eq_self,op_apply,← P.subtypeₗᵢ.norm_map,map_sub] at f
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.subtypeₗᵢ (L v)) _).trans
    (add_le_add (w v) f)

variable [Nontrivial E]

theorem shadows_high (J : E →L[ℝ] E) (w : Shadows P.subtypeₗᵢ U L δ)
    (bound : ud L 1 ≤ ε) (rank : finrank ℝ Pᗮ ≤ r)
    (nn : 0 ≤ δ+ε) (dim : 8*(r:ℝ)+2*dR E*(δ+ε)^2 ≤ dR E) :
    1/100 < bias J U := by
  have a : NearOn (1⁻¹*U) 1 r (δ+ε) := by simpa using shadows_on w bound rank
  simpa using close_high J (a.frame_close nn (by norm_num : (0:ℝ) ≤ 1)
    (by simpa using dim))

end Sketch
end BGT.Gap.Power.Rotations
