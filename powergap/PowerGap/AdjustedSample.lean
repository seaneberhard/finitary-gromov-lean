/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.TurnCut

/-! The projected covariance error changes the unprojected spectral cut by at most twice the exceptional rank. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V : Rot E} {M A B J K : E →L[ℝ] E} {x z : E}

open TensorProduct Submodule
variable {I D M₀ : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype M₀]

def adjustedSample (Q : Submodule ℝ E) (u : I → Table M₀ D) (v : (I → D) → E) :=
  raw v + (sampled u (Qᗮ.starProjection ∘ v) - raw (Qᗮ.starProjection ∘ v))

theorem projected_sample (Q : Submodule ℝ E) (u : I → Table M₀ D) (v : (I → D) → E) :
    mat (sampled u (Q.starProjection ∘ v) - raw (Q.starProjection ∘ v)) =
    Q.starProjection * mat (sampled u v - raw v) * Q.starProjection := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,inner_starProjection_left_eq_right,mat_inner,mat_inner]
  simp only [sampled,mix,raw,inner_sub_left,sum_inner,real_inner_smul_left,pairs,
    Function.comp_apply,inner_tmul,inner_starProjection_left_eq_right]

theorem adjusted_symmetric (Q : Submodule ℝ E) (u : I → Table M₀ D) (v : (I → D) → E) :
    (defect (adjustedSample Q u v)).toLinearMap.IsSymmetric := by
  let y := Qᗮ.starProjection ∘ v
  have h (x z : E) :
      ⟪mat (adjustedSample Q u v) x,z⟫ = ⟪x,mat (adjustedSample Q u v) z⟫ := by
    have a : ⟪mat (raw v) x,z⟫ = ⟪x,mat (raw v) z⟫ := raw_symm _ x z
    have b : ⟪mat (raw y) x,z⟫ = ⟪x,mat (raw y) z⟫ := raw_symm _ x z
    have c : ⟪mat (sampled u y) x,z⟫ = ⟪x,mat (sampled u y) z⟫ := sample_symm _ _ x z
    change ⟪mat (raw v + (sampled u y - raw y)) x,z⟫ = ⟪x,mat (raw v + (sampled u y - raw y)) z⟫
    simp only [map_add,map_sub,add_apply,sub_apply,inner_add_left,inner_sub_left,inner_add_right,
      inner_sub_right,a,b,c]
  intro x z
  change ⟪x-(finrank ℝ E : ℝ) • mat (adjustedSample Q u v) x,z⟫ =
    ⟪x,z-(finrank ℝ E : ℝ) • mat (adjustedSample Q u v) z⟫
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,h]

theorem adjusted_difference (Q : Submodule ℝ E) (u : I → Table M₀ D) (v : (I → D) → E)
    (f : x ∈ Qᗮ) (g : mat (sampled u v - raw v) x ∈ Qᗮ) :
    defect (adjustedSample Q u v) x = defect (sampled u v) x := by
  have y : mat (adjustedSample Q u v) x = mat (sampled u v) x := by
    rw [adjustedSample,map_add,add_apply,projected_sample,mul_apply_eq_comp,mul_apply_eq_comp,
      starProjection_eq_self_iff.mpr f,starProjection_eq_self_iff.mpr g,map_sub,sub_apply,add_sub_cancel]
  rw [defect,defect,sub_apply,sub_apply,smul_apply,smul_apply,y]

theorem adjusted_cut (P Q : Submodule ℝ E) (u : I → Table M₀ D) (v : (I → D) → E)
    {δ : ℝ} (e : ‖defect (adjustedSample Q u v) * Pᗮ.starProjection‖ ≤ δ) :
    ∃ W : Submodule ℝ E, finrank ℝ W ≤ finrank ℝ P + 2*finrank ℝ Q ∧
      ‖defect (sampled u v) * Wᗮ.starProjection‖ ≤ δ := by
  let N := adjoint (mat (sampled u v - raw v))
  let L := Q.map N.toLinearMap
  let W := P ⊔ (Q ⊔ L)
  have r : finrank ℝ L ≤ finrank ℝ Q := finrank_map_le _ _
  have j : finrank ℝ W ≤ finrank ℝ P + 2*finrank ℝ Q := by
    have i := finrank_sup_add_finrank_inf_eq P (Q ⊔ L)
    have k := finrank_sup_add_finrank_inf_eq Q L
    unfold W
    omega
  refine ⟨W,j,?_⟩
  have q : defect (sampled u v) * Wᗮ.starProjection =
      defect (adjustedSample Q u v) * Pᗮ.starProjection * Wᗮ.starProjection := by
    ext z
    have h := Wᗮ.starProjection_apply_mem z
    have a := orthogonal_le (show P ≤ W from le_sup_left) h
    have b := orthogonal_le (show Q ≤ W from le_trans le_sup_left le_sup_right) h
    have c := orthogonal_le (show L ≤ W from le_trans le_sup_right le_sup_right) h
    rw [mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,starProjection_eq_self_iff.mpr a]
    symm
    apply adjusted_difference _ _ _ b
    apply (mem_orthogonal _ _).mpr
    intro x hx
    rw [← adjoint_inner_left]
    exact (mem_orthogonal _ _).mp c _ (show N x ∈ L from ⟨x,hx,rfl⟩)
  rw [q]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    Wᗮ.starProjection_norm_le).trans e)

end Sketch
end BGT.Gap.Power.Rotations
