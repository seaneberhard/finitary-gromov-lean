/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SplitMetric

/-! Turning approximate preservation of subspaces into isometric letters on the summands and preserving both embeddings through a split. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Submodule ℝ E} {δ τ : ℝ} {M U : E ≃ₗᵢ[ℝ] E}
  {A : I → (E ≃ₗᵢ[ℝ] E)} {B : I → (P ≃ₗᵢ[ℝ] P)}
  {s t : Finset I}

def Tracks (s : Finset I) (W : I → (F ≃ₗᵢ[ℝ] F)) (A : I → (E ≃ₗᵢ[ℝ] E))
    (L R : E →ₗᵢ[ℝ] F) (δ : ℝ) : Prop :=
  ∀ x ∈ s, ∀ v : E, ‖W x (L v) - R (A x v)‖ ≤ δ*‖v‖

theorem Tracks.restrict_block {W : I → (F ≃ₗᵢ[ℝ] F)} {L R : E →ₗᵢ[ℝ] F}
    (h : Tracks s W A L R δ) (sub : t ⊆ s) (part : Follows t A M P B τ)
    {η : ℝ} (ok : δ + τ ≤ η) :
    Tracks t W B (L.comp P.subtypeₗᵢ)
      (R.comp (M.toLinearIsometry.comp P.subtypeₗᵢ)) η := by
  intro x hx v
  have a := h x (sub hx) v
  rw [norm_coe] at a
  have b : ‖R (A x v) - R (M (B x v))‖ ≤ τ*‖v‖ := by
    rw [← map_sub,R.norm_map]
    exact part _ hx v
  change ‖W x (L v) - R (M (B x v))‖ ≤ _
  rw [← sub_add_sub_cancel _ (R (A x v))]
  apply (norm_add_le _ _).trans
  exact (add_le_add a b).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right ok (norm_nonneg _))

variable [FiniteDimensional ℝ E]

/-- Every relative letter sends this subspace to within the stated
tolerance of the same subspace. -/
def Preserves (s : Finset I) (A : I → (E ≃ₗᵢ[ℝ] E)) (M : E ≃ₗᵢ[ℝ] E)
    (P : Submodule ℝ E) (τ : ℝ) : Prop :=
  ∀ x ∈ s, ∀ v : P, ‖M.symm (A x v) - P.starProjection (M.symm (A x v))‖ ≤ τ*‖v‖

theorem on_part (p : 0 ≤ τ) (small : τ < 1)
    (close : ∀ v : P, ‖M.symm (U v) - P.starProjection (M.symm (U v))‖ ≤ τ*‖v‖) :
    ∃ V : P ≃ₗᵢ[ℝ] P, ∀ v : P, ‖U v - M (V v)‖ ≤ 2*τ*‖v‖ := by
  let T : P →L[ℝ] P := P.orthogonalProjectionOnto.comp
    ((op M.symm * op U).comp P.subtypeₗᵢ.toContinuousLinearMap)
  have up : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    have e := (P.orthogonalProjectionOnto.le_opNorm (M.symm (U v))).trans
      (mul_le_mul_of_nonneg_right P.orthogonalProjectionOnto_norm_le (norm_nonneg _))
    rw [M.symm.norm_map,U.norm_map,norm_coe] at e
    exact e
  have diff (v : P) : ‖U v - M (T v)‖ ≤ τ*‖v‖ := by
    rw [← M.symm.norm_map, map_sub, M.symm_apply_apply]
    exact close v
  have lo (v : P) : (1-τ)*‖v‖ ≤ ‖T v‖ := by
    have h := norm_sub_norm_le (U v) (M (T v))
    rw [U.norm_map,M.norm_map,norm_coe,norm_coe] at h
    linarith only [h,diff v]
  obtain ⟨V,near⟩ := polar T p small up lo
  refine ⟨V,fun v => ?_⟩
  rw [← sub_add_sub_cancel _ (M (T v))]
  apply (norm_add_le _ _).trans
  rw [two_mul,add_mul]
  refine add_le_add (diff v) ?_
  rw [← map_sub,M.norm_map,← Submodule.coe_sub,norm_coe,norm_sub_rev]
  exact ((op V-T).le_opNorm v).trans (mul_le_mul_of_nonneg_right near (norm_nonneg _))

theorem Preserves.letters (h : Preserves s A M P τ) (p : 0 ≤ τ) (small : τ < 1) :
    ∃ B : I → (P ≃ₗᵢ[ℝ] P), Follows s A M P B (2*τ) := by
  classical
  have pick (x : I) : ∃ V : P ≃ₗᵢ[ℝ] P, x ∈ s →
      ∀ v : P, ‖A x v - M (V v)‖ ≤ 2*τ*‖v‖ := by
    by_cases hx : x ∈ s
    · obtain ⟨V,ok⟩ := on_part p small (h _ hx)
      exact ⟨V,fun _ => ok⟩
    exact ⟨1,fun e => (hx e).elim⟩
  choose B ok using pick
  exact ⟨B,ok⟩

end BGT.Gap.Power.Rotations
