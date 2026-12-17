/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Strong

/-! Partitioning labels by any recorded data. A single cell retains the original diameter cover up to the number of possible transcripts. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

variable {I E F : Type} [Finite I] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {ρ σ : ℝ} {s : Finset I} {A : I → E} {N : ℕ}

theorem split_by_label (g : I → ℕ) (s : Finset I) (A : I → E) (ρ : ℝ) :
    cost s A ρ ≤ ∑ k ∈ s.image g, cost (s.filter (fun i => g i = k)) A ρ := by
  let t := fun k => s.filter (fun i => g i = k)
  choose f count cover using fun k => realization (t k) A ρ
  let F := fun i => Nat.pair (g i) (f (g i) i)
  refine cells.bound ⟨F,?_,?_⟩
  · have sub : s.image F ⊆ (s.image g).biUnion
        (fun k => ((t k).image (f k)).image (Nat.pair k)) := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have m : i ∈ t (g i) := mem_filter.mpr ⟨hi,rfl⟩
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hi,mem_image_of_mem _ (mem_image_of_mem _ m)⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
    exact fun k _ => card_image_le.trans (count k)
  intro i hi j hj ne eq
  have pair := Nat.pair_eq_pair.mp eq
  have e := pair.2
  rw [pair.1] at e
  exact cover (g j) i (mem_filter.mpr ⟨hi,pair.1⟩) j (mem_filter.mpr ⟨hj,rfl⟩) ne e

theorem select_color (g : I → ℕ) (s : Finset I) (A : I → E) (ρ : ℝ) (ne : s.Nonempty) :
    ∃ t ⊆ s, t.Nonempty ∧ cost s A ρ ≤ (s.image g).card * cost t A ρ ∧
      ∀ i ∈ t, ∀ j ∈ t, g i = g j := by
  let u := fun k => s.filter (fun i => g i = k)
  obtain ⟨k,hk,maximal⟩ := exists_max_image (s.image g) (fun k => cost (u k) A ρ)
    (ne.image _)
  refine ⟨u k,filter_subset _ _,?_,?_,?_⟩
  · obtain ⟨i,hi,e⟩ := mem_image.mp hk
    exact ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
  · exact (split_by_label g s A ρ).trans
      (sum_le_card_nsmul _ _ _ maximal)
  intro i hi j hj
  exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm

theorem select_data (ne : s.Nonempty) (pos : 0 ≤ σ) {B : I → F} (small : cost s B σ ≤ N)
    (A : I → E) (ρ : ℝ) :
    ∃ t ⊆ s, t.Nonempty ∧ cost s A ρ ≤ N * cost t A ρ ∧
      ∀ i ∈ t, ∀ j ∈ t, ‖B i - B j‖ ≤ σ := by
  obtain ⟨g,num,col⟩ := realization s B σ
  obtain ⟨t,sub,good,keep,e⟩ := select_color g s A ρ ne
  refine ⟨t,sub,good,keep.trans (Nat.mul_le_mul_right _ (num.trans small)),?_⟩
  exact fun i hi j hj => close_in_cell pos col _ (sub hi) _ (sub hj) (e i hi j hj)

theorem unit_family_cost [NormedSpace ℝ F] [FiniteDimensional ℝ F] (s : Finset I)
    (B : I → F) (small : ∀ i ∈ s, ‖B i‖ ≤ 1) (l : ℕ) :
    cost s B ((2:ℝ)^l)⁻¹ ≤ 2^((l+3)*finrank ℝ F) := by
  have a : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  refine volume_cost s B (by positivity : 0 < ((2:ℝ)^l)⁻¹/4) (by linarith)
    ?_ small
  rw [pow_add]
  field_simp
  linarith

theorem tuple_cost [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} (s : Finset I) (U : I → (F ≃ₗᵢ[ℝ] F)) (v : Fin m → F)
    (unit : ∀ j, ‖v j‖ ≤ 1) (l : ℕ) :
    cost s (fun i j => U i (v j)) ((2:ℝ)^l)⁻¹ ≤ 2^((l+3)*(m*finrank ℝ F)) := by
  have bound (i : I) (_ : i ∈ s) : ‖(fun j => U i (v j))‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ((U i).norm_map _).le.trans (unit _)
  have e := unit_family_cost s _ bound l
  simpa only [Module.finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] using e

theorem fix_tuple [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} (ne : s.Nonempty) (U : I → (F ≃ₗᵢ[ℝ] F)) (v : Fin m → F)
    (unit : ∀ j, ‖v j‖ ≤ 1) (l : ℕ) (ρ : ℝ) :
    ∃ t ⊆ s, t.Nonempty ∧
      price s U ρ ≤ 2^((l+3)*(m*finrank ℝ F))*price t U ρ ∧
      ∀ i ∈ t, ∀ j ∈ t, ∀ k, ‖U i (v k)-U j (v k)‖ ≤ ((2:ℝ)^l)⁻¹ := by
  have p : 0 ≤ ((2:ℝ)^l)⁻¹ := by positivity
  obtain ⟨t,sub,ok,cost,eq⟩ := select_data ne p (tuple_cost s U v unit l)
    (fun x => op (U x)) ρ
  refine ⟨t,sub,ok,cost,fun i hi j hj k => ?_⟩
  exact (pi_norm_le_iff_of_nonneg p).mp (eq i hi j hj) k

end BGT.Gap.Power.Rotations
