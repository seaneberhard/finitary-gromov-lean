import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Finite-dimensional covering at general scales

The Haar measure calculation generalizes Mathlib's
`Besicovitch.card_le_of_separated` to arbitrary radii and finite indexed families.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open MeasureTheory Module Metric
open scoped ENNReal
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compare the volumes of disjoint balls around separated images. We
sum over the original indices, which later serve as coset representatives. -/
theorem image_packing (s : Finset ι) (f : ι → E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (h : ∀ i ∈ s, ‖f i‖ ≤ R)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2*ε ≤ ‖f i - f j‖) :
    (s.card : ℝ) ≤ ((ε+R)/ε)^(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hpos : 0 < ε+R := by positivity
  have hp : (s : Set ι).PairwiseDisjoint (fun i => Metric.ball (f i) ε) := by
    intro i hi j hj hne
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm,←two_mul]
    exact hsep i hi j hj hne
  have hs : (⋃ i ∈ s, Metric.ball (f i) ε) ⊆ Metric.ball 0 (ε+R) := by
    refine Set.iUnion₂_subset fun i hi => Metric.ball_subset_ball' ?_
    rw [dist_zero_right]
    exact add_le_add le_rfl (h i hi)
  have hμ := measure_mono (μ := μ) hs
  rw [measure_biUnion_finset hp (fun _ _ => measurableSet_ball),
    μ.addHaar_ball_of_pos _ hpos] at hμ
  simp only [μ.addHaar_ball_of_pos _ hε, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hμ
  have hc : (s.card : ℝ≥0∞) * ENNReal.ofReal (ε^finrank ℝ E) ≤
      ENNReal.ofReal ((ε+R)^finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).mp hμ
  have ht := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hpos.le _) hc
  rw [div_pow,le_div_iff₀ (pow_pos hε _)]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hε.le _)] using ht

/-- A maximal separated subfamily also covers. This works for a finite
family of indices even when the range of f has repetitions. -/
theorem image_net (s : Finset ι) (f : ι → E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (h : ∀ i ∈ s, ‖f i‖ ≤ R) :
    ∃ t : Finset ι, t ⊆ s ∧ (t.card : ℝ) ≤ ((ε+R)/ε)^(finrank ℝ E) ∧
      ∀ j ∈ s, ∃ i ∈ t, ‖f i - f j‖ ≤ 2*ε := by
  classical
  let sep := fun t : Finset ι => ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 2*ε ≤ ‖f i - f j‖
  have ne : (s.powerset.filter sep).Nonempty := ⟨∅,by simp [sep]⟩
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image _ Finset.card ne
  obtain ⟨hsub,hsep⟩ := Finset.mem_filter.mp ht
  have hsub' := Finset.mem_powerset.mp hsub
  refine ⟨t,hsub',image_packing t f hR hε (fun _ hi => h _ (hsub' hi)) hsep,?_⟩
  intro j hj
  by_contra! hbad
  have hnj : j ∉ t := by
    intro hmem
    have := hbad j hmem
    simp at this
    linarith
  have he : sep (insert j t) := by
    intro a ha0 b hb0 hne
    rcases Finset.mem_insert.mp ha0 with rfl | ha <;>
      rcases Finset.mem_insert.mp hb0 with rfl | hb
    · contradiction
    · exact (norm_sub_rev _ _).le.trans' (hbad _ hb).le
    · exact (hbad _ ha).le
    · exact hsep a ha b hb hne
  exact (Finset.card_lt_card (Finset.ssubset_insert hnj)).not_ge
    (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj hsub'),he⟩))

end Vtlean.NonVN
