/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.Diameter

/-! Volume bounds for diameter covers. The disjoint ball calculation adapts BGT.Walks.norm_packing in GrowthGap.RotationPacking by Anish Gupta. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open MeasureTheory Metric
open scoped ENNReal

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem ball_count (s : Finset I) (u : I → E) {a R : ℝ} {l : ℕ} (p : 0 < a)
    (fits : R + a ≤ 2^l * a) (bound : ∀ i ∈ s, ‖u i‖ ≤ R)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a+a ≤ ‖u i - u j‖) :
    s.card ≤ 2^(l*finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have dis : Set.PairwiseDisjoint (↑s) (fun i => Metric.ball (u i) a) := by
    intro i hi j hj ne
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    exact apart _ hi _ hj ne
  have sub : (⋃ i ∈ s, Metric.ball (u i) a) ⊆ Metric.ball (0 : E) (2^l*a) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right]
    exact (add_le_add_right (bound i hi) a).trans ((add_comm _ _).le.trans fits)
  have b := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_ball),
    μ.addHaar_ball_mul_of_pos 0 (by positivity : (0:ℝ) < 2^l)] at b
  simp only [μ.addHaar_ball_center,Finset.sum_const,nsmul_eq_mul] at b
  have c := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ p).ne'
    measure_ball_lt_top.ne).mp b
  have e := ENNReal.toReal_le_of_le_ofReal (by positivity) c
  rw [pow_mul]
  exact_mod_cast e

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem net_exists (s : Finset I) (u : I → E) {r : ℝ} (p : 0 ≤ r) :
    ∃ t : Finset I, t ⊆ s ∧ (∀ i ∈ t, ∀ j ∈ t, i ≠ j → r < ‖u i - u j‖) ∧
      ∀ i ∈ s, ∃ j ∈ t, ‖u i - u j‖ ≤ r := by
  classical
  let sep := fun t : Finset I => ∀ i ∈ t, ∀ j ∈ t, i ≠ j → r < ‖u i - u j‖
  have ok : (s.powerset.filter sep).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [sep]⟩⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image _ Finset.card ok
  obtain ⟨ts,good⟩ := mem_filter.mp ht
  have subset := mem_powerset.mp ts
  refine ⟨t,subset,good,?_⟩
  intro i hi
  by_contra! far
  have miss : i ∉ t := by
    intro mem
    have a := far i mem
    rw [sub_self,norm_zero] at a
    exact p.not_gt a
  have ht' : insert i t ∈ s.powerset.filter sep := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi subset),?_⟩
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|hjt <;> rcases mem_insert.mp hk with rfl|hkt
    · exact (ne rfl).elim
    · exact far _ hkt
    · rw [norm_sub_rev]; exact far _ hjt
    exact good _ hjt _ hkt ne
  have a := maximal _ ht'
  rw [card_insert_of_notMem miss] at a
  omega

variable [Finite I]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem net_to_cells (s : Finset I) (u : I → E) {t : Finset I} {r ρ : ℝ}
    (span : r+r ≤ ρ) (near : ∀ i ∈ s, ∃ j ∈ t, ‖u i - u j‖ ≤ r) :
    cost s u ρ ≤ t.card := by
  classical
  have ex (i : I) : ∃ j, i ∈ s → j ∈ t ∧ ‖u i - u j‖ ≤ r := by
    by_cases h : i ∈ s
    · obtain ⟨j,hj,le⟩ := near i h
      exact ⟨j,fun _ => ⟨hj,le⟩⟩
    exact ⟨i,fun a => (h a).elim⟩
  choose f hf using ex
  obtain ⟨g,hg⟩ := number_labels I
  refine cells.bound ⟨fun i => g (f i),?_,?_⟩
  · refine (card_le_card (t := t.image g) ?_).trans card_image_le
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_image_of_mem g (hf i hi).1
  intro i hi j hj _ eq
  have a := (hf i hi).2
  have b := (hf j hj).2
  rw [hg eq] at a
  rw [norm_sub_rev] at b
  rw [← sub_add_sub_cancel (u i) (u (f j)) (u j)]
  exact (norm_add_le _ _).trans ((add_le_add a b).trans span)

theorem volume_cost (s : Finset I) (u : I → E) {a R ρ : ℝ} {l : ℕ} (p : 0 < a)
    (spread : (a+a)+(a+a) ≤ ρ) (fits : R + a ≤ 2^l * a)
    (bound : ∀ i ∈ s, ‖u i‖ ≤ R) : cost s u ρ ≤ 2^(l*finrank ℝ E) := by
  obtain ⟨t,sub,sep,cover⟩ := net_exists s u (add_nonneg p.le p.le)
  exact (net_to_cells s u spread cover).trans
    (ball_count t u p fits (fun i hi => bound _ (sub hi))
      (fun _ hi _ hj ne => (sep _ hi _ hj ne).le))

theorem small_cost (s : Finset I) (u : I → E) {ρ : ℝ} (diam : 1/10000 ≤ ρ)
    (bound : ∀ i ∈ s, ‖u i‖ ≤ 1) : cost s u ρ ≤ 2^(16*finrank ℝ E) :=
  volume_cost s u (by norm_num : (0:ℝ) < 1/40000) (by linarith) (by norm_num) bound

end BGT.Gap.Power.Rotations
