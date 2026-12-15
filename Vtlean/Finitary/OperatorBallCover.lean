import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The fixed-radius operator-ball cover

The volume argument uses the norm itself, so its cardinal bound has no
additional dimension factor. It also applies to the zero-dimensional space.
-/

open Metric Set Module MeasureTheory
open scoped ENNReal Topology

namespace Vtlean.Finitary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Function in
/-- Disjoint balls of radius `1/2000` give the exact fixed-radius packing bound. -/
theorem card_fixed_separated_unit_ball (s : Finset E) (hs : ∀ c ∈ s, ‖c‖ ≤ 1)
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 0.001 ≤ ‖c - d‖) :
    s.card ≤ 2001 ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := 1 / 2000
  let r : ℝ := 2001 / 2000
  have hr : 0 < r := by norm_num [r]
  set A := ⋃ c ∈ s, ball (c : E) δ with hA
  have hd : Set.Pairwise (s : Set E) (Disjoint on fun c => ball (c : E) δ) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    convert h c hc d hd hcd using 1; norm_num [δ]
  have hsub : A ⊆ ball (0 : E) r := by
    refine iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    calc
      δ + dist x 0 ≤ δ + 1 := by rw [dist_zero_right]; linarith [hs x hx]
      _ = r := by norm_num [δ, r]
  have hv : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1) := by
    calc
      (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) = μ A := by
        rw [hA, measure_biUnion_finset hd fun c _ => measurableSet_ball]
        have hδ : 0 < δ := by norm_num [δ]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) r) := measure_mono hsub
      _ = ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1) := by
        simp only [μ.addHaar_ball_of_pos _ hr]
  have hv' : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) ≤
      ENNReal.ofReal (r ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).1 hv
  have hreal : (s.card : ℝ) ≤ (2001 : ℝ) ^ finrank ℝ E := by
    have := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hr.le _) hv'
    simpa [r, δ, div_eq_mul_inv, mul_pow] using this
  exact mod_cast hreal

/-- The unit ball admits a `0.001` cover with at most `2001^dim` centers in the ball. -/
theorem exists_fixed_unit_ball_cover :
    ∃ C : Finset E, C.card ≤ 2001 ^ finrank ℝ E ∧
      (∀ c ∈ C, ‖c‖ ≤ 1) ∧ ∀ x : E, ‖x‖ ≤ 1 → ∃ c ∈ C, dist x c ≤ 0.001 := by
  classical
  let P : Finset E → Prop := fun s => (∀ c ∈ s, ‖c‖ ≤ 1) ∧
    ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 0.001 ≤ ‖c - d‖
  let N : Set ℕ := {n | ∃ s : Finset E, P s ∧ s.card = n}
  have hbound : BddAbove N := by
    refine ⟨2001 ^ finrank ℝ E, ?_⟩
    rintro n ⟨s, hs, rfl⟩
    exact card_fixed_separated_unit_ball s hs.1 hs.2
  have hnonempty : N.Nonempty := ⟨0, ∅, by simp [P], rfl⟩
  obtain ⟨C, hC, hcard⟩ := hnonempty.csSup_mem hbound.finite
  refine ⟨C, card_fixed_separated_unit_ball C hC.1 hC.2, hC.1, ?_⟩
  intro x hx
  by_contra! hfar
  have hxC : x ∉ C := by
    intro hmem
    have := hfar x hmem
    norm_num at this
  have hinsert : P (insert x C) := by
    constructor
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hx
      · exact hC.1 c hc
    · intro c hc d hd hcd
      rcases Finset.mem_insert.mp hc with heq | hcC
      · subst c
        have hdC : d ∈ C := (Finset.mem_insert.mp hd).resolve_left (Ne.symm hcd)
        simpa only [dist_eq_norm] using (hfar d hdC).le
      · rcases Finset.mem_insert.mp hd with heq | hdC
        · subst d
          simpa only [dist_eq_norm, norm_sub_rev c x] using (hfar c hcC).le
        · exact hC.2 c hcC d hdC hcd
  have hle := le_csSup hbound (show (insert x C).card ∈ N from ⟨_, hinsert, rfl⟩)
  rw [Finset.card_insert_of_notMem hxC, hcard] at hle
  omega

/-- The real operator space has exactly the square of the original dimension. -/
theorem finrank_real_continuous_end : finrank ℝ (E →L[ℝ] E) = (finrank ℝ E) ^ 2 := by
  rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap]
  ring

/-- The manuscript's fixed cover in the operator norm, including dimension zero. -/
theorem exists_fixed_operator_ball_cover :
    ∃ C : Finset (E →L[ℝ] E), C.card ≤ 2001 ^ ((finrank ℝ E) ^ 2) ∧
      (∀ c ∈ C, ‖c‖ ≤ 1) ∧
      ∀ A : E →L[ℝ] E, ‖A‖ ≤ 1 → ∃ c ∈ C, dist A c ≤ 0.001 := by
  simpa only [finrank_real_continuous_end] using
    (exists_fixed_unit_ball_cover (E := E →L[ℝ] E))

end Vtlean.Finitary
