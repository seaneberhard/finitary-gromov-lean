import Vtlean.FiniteSimple.Metric
import Vtlean.FiniteSimple.Collapse
import Vtlean.NonVN.IntegerGrowth

/-!
# Growth up to and including the diameter

Use the common short series directly. No virtual nilpotence or cyclic
extension estimate is needed for this conclusion.
-/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Vtlean.FiniteSimple
universe u
variable {G : Type u} [Group G]

variable [Finite G] [IsSimpleGroup G] {S : Finset G} {R b : ℝ}

/-- Small growth at R > 1 implies a much smaller diameter. -/
theorem diam_le_short_of_small_ball (hsr : ShortSeries.{u} b)
    (hna : ¬ IsMulCommutative G) (hs : Subgroup.closure (S : Set G) = ⊤)
    (hr : 1 < R) (hsmall : log ((ball S R).card : ℝ) < growthTerm b R) :
    ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤ R ^ ((1:ℝ)/10) :=
  (diam_le_iff hs (zero_lt_one.trans (one_lt_short hr)).le).mpr
    ((hasSeries_iff_full hna).mp (hsr S R hs hr hsmall))

/-- The strict exponent reduction is essential at R equal to the diameter. -/
theorem growth_of_short (hsr : ShortSeries.{u} b)
    (hna : ¬ IsMulCommutative G) (hs : Subgroup.closure (S : Set G) = ⊤)
    (hr : 1 ≤ R) (hd : R ≤ ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ)) :
    growthTerm b R ≤ log ((ball S R).card : ℝ) := by
  rcases hr.eq_or_lt with rfl | hr
  · exact growth_at_one _ _
  by_contra! hsmall
  exact (Real.rpow_lt_self_of_one_lt hr (by norm_num : (1:ℝ)/10 < 1)).not_ge
    (hd.trans (diam_le_short_of_small_ball hsr hna hs hr hsmall))

theorem growth_at (hna : ¬ IsMulCommutative G)
    (hs : Subgroup.closure (S : Set G) = ⊤)
    (hr : 1 ≤ R) (hd : R ≤ ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ)) :
    growthTerm growthConstant R ≤ log ((ball S R).card : ℝ) :=
  growth_of_short uniform_series hna hs hr hd

/-- The same fully numerical constant as in the infinite group bound. -/
theorem growth_explicit (hna : ¬ IsMulCommutative G)
    (hs : Subgroup.closure (S : Set G) = ⊤)
    (hr : 1 ≤ R) (hd : R ≤ ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ)) :
    exp (-9000000) * (log R)^2 / (log (exp 1 + log R))^4 ≤ log ((ball S R).card : ℝ) :=
  (growthTerm_mono growthConstant_lower).trans (growth_at hna hs hr hd)

/-- The first conclusion of Eberhard–Manners, Theorem simple. -/
theorem growth :
    ∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G],
        ¬ IsMulCommutative G →
        ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
        ∀ R : ℝ, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) →
          b * (log R)^2 / (log (exp 1 + log R))^4 ≤ log ((ball S R).card : ℝ) :=
  ⟨growthConstant, growthConstant_pos, fun hna _ hs _ hr hd => growth_at hna hs hr hd⟩

theorem growth_rpow (hna : ¬ IsMulCommutative G)
    (hs : Subgroup.closure (S : Set G) = ⊤)
    (hr : 1 ≤ R) (hd : R ≤ ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ)) :
    R ^ (exp (-9000000) * log R / (log (exp 1 + log R))^4) ≤ ((ball S R).card : ℝ) :=
  (growth_iff_rpow hr).mp (growth_explicit hna hs hr hd)

end Vtlean.FiniteSimple
