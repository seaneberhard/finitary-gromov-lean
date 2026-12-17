/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.ComplexOn

/-! Approximation by a map with small-dimensional range. All errors here are in operator norm. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open ContinuousLinearMap Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r s : ℕ} {δ η : ℝ} {D F X : E →L[ℝ] E} {P : Submodule ℝ E}

def RankError (D : E →L[ℝ] E) (r : ℕ) (δ : ℝ) : Prop :=
  ∃ (P : Submodule ℝ E) (Y : E →L[ℝ] E), finrank ℝ P ≤ r ∧ (∀ v, Y v ∈ P) ∧ ‖D-Y‖ ≤ δ

theorem RankError.relax (h : RankError D r δ) (hr : r ≤ s) (hd : δ ≤ η) :
    RankError D s η := by
  obtain ⟨P,Y,p,m,e⟩ := h
  exact ⟨P,Y,p.trans hr,m,e.trans hd⟩

theorem RankError.right (h : RankError D r δ) (k : ‖X‖ ≤ 1) :
    RankError (D*X) r δ := by
  obtain ⟨P,Y,p,m,e⟩ := h
  refine ⟨P,Y*X,p,fun v => m (X v),?_⟩
  rw [← sub_mul]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) k).trans e)

theorem RankError.neg (h : RankError D r δ) : RankError (-D) r δ := by
  obtain ⟨P,Y,p,m,e⟩ := h
  exact ⟨P,-Y,p,fun v => P.neg_mem (m v),by rw [← neg_sub',norm_neg]; exact e⟩

theorem rankError_zero (d : 0 ≤ δ) : RankError (0 : E →L[ℝ] E) r δ :=
  ⟨⊥,0,by simp,fun _ => by simp,by simpa⟩

variable [FiniteDimensional ℝ E]

theorem RankError.add (h : RankError D r δ) (k : RankError F s η) :
    RankError (D+F) (r+s) (δ+η) := by
  obtain ⟨P,Y,p,m,e⟩ := h
  obtain ⟨Q,Z,q,n,f⟩ := k
  refine ⟨P ⊔ Q,Y+Z,by have := finrank_sup_add_finrank_inf_eq P Q; omega,?_,?_⟩
  · exact fun v => Submodule.mem_sup.mpr ⟨Y v,m v,Z v,n v,rfl⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add e f)

theorem rankError_proj (dim : finrank ℝ P ≤ r) (h : ‖Pᗮ.starProjection * D‖ ≤ δ) :
    RankError D r δ := by
  refine ⟨P,P.starProjection * D,dim,fun v => P.starProjection_apply_mem (D v),?_⟩
  have eq : Pᗮ.starProjection = 1 - P.starProjection := P.starProjection_orthogonal
  rwa [eq,sub_mul,one_mul] at h

theorem rankError_domain (dim : finrank ℝ P ≤ r) (h : ‖D * Pᗮ.starProjection‖ ≤ δ) :
    RankError D r δ := by
  refine ⟨P.map D.toLinearMap,D*P.starProjection,
    (Submodule.finrank_map_le _ _).trans dim,fun v =>
      Submodule.mem_map.mpr ⟨_,P.starProjection_apply_mem v,rfl⟩,?_⟩
  have eq : Pᗮ.starProjection = 1 - P.starProjection := P.starProjection_orthogonal
  rwa [eq,mul_sub,mul_one] at h

end BGT.Gap.Power.Rotations
