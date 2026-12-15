import Vtlean.Finitary.CyclicSeries
import Vtlean.Finitary.DerivedQuotient

/-! # Cyclic refinements of the actual derived factors -/

namespace Vtlean.Finitary

variable (G : Type*) [Group G]

/-- A finitely generated derived factor has a genuine finite cyclic series. -/
theorem derived_factor_polycyclic (i : ℕ) (hfg : (derivedSeries G i).FG) :
    IsPolycyclic ((derivedSeries G i) ⧸
      (derivedSeries G (i + 1)).subgroupOf (derivedSeries G i)) := by
  have := derived_factor_fg G i hfg
  exact isPolycyclic_of_fg_of_comm _ (derived_factor_comm G i)

/-- Every consecutive factor of the terminating quotient derived series admits
cyclic refinement when the original derived levels are finitely generated. -/
theorem derived_quotient_factors_polycyclic (n : ℕ)
    (hfg : ∀ i ≤ n, (derivedSeries G i).FG) (i : ℕ) :
    IsPolycyclic ((derivedSeries (G ⧸ derivedSeries G n) i) ⧸
      (derivedSeries (G ⧸ derivedSeries G n) (i + 1)).subgroupOf
        (derivedSeries (G ⧸ derivedSeries G n) i)) :=
  derived_factor_polycyclic _ i (derived_quotient_levels_fg G n hfg i)

end Vtlean.Finitary
