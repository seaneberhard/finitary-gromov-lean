/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StrongStages

/-! Covering after losing columns. Charge only for the missing columns at a fixed small diameter, and keep the larger diameter available for the compressed operators. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open Submodule ContinuousLinearMap

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s u : Finset I} {A : I → Rot F} {B : I → Rot E}
  {L R : E →ₗᵢ[ℝ] F} {δ ρ σ ε : ℝ} {i j : I}

def columns (P : Submodule ℝ F) (X : Rot F) : P →L[ℝ] F :=
  (op X).comp P.subtypeL

theorem columns_le (P : Submodule ℝ F) (X : Rot F) : ‖columns P X‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  change ‖X v‖ ≤ _
  rw [X.norm_map,norm_coe,one_mul]

theorem Tracks.near (a : Tracks s A B L R δ) (x : i ∈ s) (y : j ∈ s)
    (close : ‖op (B i)-op (B j)‖ ≤ σ) (v : E) :
    ‖A i (L v)-A j (L v)‖ ≤ (σ+2*δ)*‖L v‖ := by
  have e := component_near close v
  have z := three_distances (A i (L v)) (A j (L v)) (R (B i v)) (R (B j v))
  rw [← map_sub R,R.norm_map] at z
  rw [L.norm_map]
  exact z.trans ((add_le_add (add_le_add (a _ x v) e) (a _ y v)).trans_eq (by ring))

variable [FiniteDimensional ℝ F]

theorem Tracks.with_columns (a : Tracks s A B L R δ) (x : i ∈ s) (y : j ∈ s)
    (sp : 0 ≤ σ) (dp : 0 ≤ δ) (ep : 0 ≤ ε) (fit : σ+2*δ+ε ≤ ρ)
    (close : ‖op (B i)-op (B j)‖ ≤ σ)
    (other : ‖columns (L.toLinearMap.range)ᗮ (A i)-columns (L.toLinearMap.range)ᗮ (A j)‖ ≤ ε) :
    ‖op (A i)-op (A j)‖ ≤ ρ := by
  let P := L.toLinearMap.range
  apply opNorm_le_bound _ (by linarith only [sp,dp,ep,fit])
  intro z
  let w := Pᗮ.orthogonalProjectionOnto z
  obtain ⟨v,hv⟩ := LinearMap.mem_range.mp (P.starProjection_apply_mem z)
  change L v = P.starProjection z at hv
  have split : L v + (w:F) = z := by
    rw [hv]
    exact starProjection_add_starProjection_orthogonal (K := P) z
  have lv : ‖L v‖ ≤ ‖z‖ := by
    rw [hv]
    exact (P.starProjection.le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg _) P.starProjection_norm_le)
  have lw : ‖w‖ ≤ ‖z‖ := (Pᗮ.orthogonalProjectionOnto.le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg _) Pᗮ.orthogonalProjectionOnto_norm_le)
  have e : ‖A i w-A j w‖ ≤ ε * ‖z‖ :=
    ((columns Pᗮ (A i)-columns Pᗮ (A j)).le_opNorm w).trans
      (mul_le_mul other lw (norm_nonneg _) ep)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right fit (norm_nonneg z))
  rw [add_mul,sub_apply,op_apply,op_apply]
  conv => lhs; rw [← split]
  rw [map_add,map_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add
    ((a.near x y close v).trans (mul_le_mul_of_nonneg_left lv (by positivity))) e)

variable [Finite I]

theorem columns_cost (P : Submodule ℝ F) (s : Finset I) (A : I → Rot F) (l : ℕ) :
    cost s (fun i => columns P (A i)) ((2:ℝ)^l)⁻¹ ≤
      2^((l+3)*(finrank ℝ P * finrank ℝ F)) := by
  have a := unit_family_cost s (fun i => columns P (A i)) (fun _ _ => columns_le _ _) l
  rwa [← (LinearMap.toContinuousLinearMap : (P →ₗ[ℝ] F) ≃ₗ[ℝ] P →L[ℝ] F).finrank_eq,
    Module.finrank_linearMap] at a

theorem Tracks.price_bound {l k : ℕ} (a : Tracks s A B L R δ)
    (ne : s.Nonempty) (sp : 0 ≤ σ) (dp : 0 ≤ δ)
    (fit : σ+2*δ+((2:ℝ)^l)⁻¹ ≤ ρ) (dim : finrank ℝ F ≤ finrank ℝ E + k) :
    price s A ρ ≤ 2^((l+3)*(k*finrank ℝ F))*price s B σ := by
  let P := L.toLinearMap.range
  have rank : finrank ℝ P = finrank ℝ E :=
    LinearMap.finrank_range_of_inj (f := L.toLinearMap) L.injective
  have d := P.finrank_add_finrank_orthogonal
  have room : finrank ℝ Pᗮ ≤ k := by omega
  obtain ⟨u,sub,_,keep,c⟩ := select_data ne (by positivity) (columns_cost Pᗮ s A l)
    (fun i => op (A i)) ρ
  refine keep.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ room))) ?_)
  obtain ⟨g,m,b⟩ := realization s (fun i => op (B i)) σ
  exact cells.bound ⟨g,(card_le_card (image_subset_image sub)).trans m,
    fun i hi j hj diff eq => a.with_columns (sub hi) (sub hj) sp dp (by positivity)
      fit (b _ (sub hi) _ (sub hj) diff eq) (c _ hi _ hj)⟩

end BGT.Gap.Power.Rotations
