import Vtlean.NonVN.Cutoff

/-!
# The short series at a single real radius

The common subnormal series is unconditional. We also give a route
through the full cyclic extension estimate. Growth.lean uses the
sufficient single-radius estimate proved in CyclicStep.lean.
-/

open scoped Pointwise
open Real
noncomputable section
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

theorem evaluation_packing : EvaluationPacking.{u} (exp 1200000) (1/400000) :=
  packing_of_band le_rfl (band_selection _)

theorem word_reduction : WordReduction.{u} (exp 1200000) ((1/400000)/52) :=
  word_reduction_of_packing (by linarith [Real.add_one_le_exp 1200000]) evaluation_packing

/-- The common subnormal series, with no cyclic extension input. -/
theorem short_series : ∃ b : ℝ, 0 < b ∧ ShortSeries.{u} b :=
  short_series_of_reduction (by linarith [Real.add_one_le_exp 1200000]) (by norm_num)
    word_reduction

theorem short_series_explicit :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G) (R : ℝ),
        Subgroup.closure (S : Set G) = ⊤ → 1 < R →
        Real.log ((ball S R).card : ℝ) <
          b * (Real.log R)^2 / (Real.log (Real.exp 1 + Real.log R))^4 →
        ∃ q, Series (ball S (R ^ ((1:ℝ)/10))) ⊥ ⊤ q := short_series

/-- Alternative route via the stronger cyclic extension estimate. -/
theorem nonVN_growth_of_cyclic {C : ℝ} (hC : 1 ≤ C) (hST : CyclicExtension.{u} C) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ¬ Group.IsVirtuallyNilpotent G →
        ∀ R : ℝ, 1 ≤ R →
          b * (Real.log R)^2 / (Real.log (Real.exp 1 + Real.log R))^4 ≤
            Real.log ((ball S R).card : ℝ) := by
  obtain ⟨b,hb,hs⟩ := short_series.{u}
  exact of_short_and_cyclic hb hC hs hST

end Vtlean.NonVN
