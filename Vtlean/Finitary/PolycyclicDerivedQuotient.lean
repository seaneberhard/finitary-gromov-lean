import Vtlean.Finitary.CyclicSeriesTransport
import Vtlean.Finitary.CyclicDerivedFactors

/-! # Polycyclicity of the constructed derived quotient -/

namespace Vtlean.Finitary

variable (G : Type*) [Group G]

/-- A terminating derived series with finitely generated levels has a finite
cyclic refinement. The proof assembles the actual factor refinements by extensions. -/
theorem isPolycyclic_of_derived_series_fg (n : ℕ)
    (hbot : derivedSeries G n = ⊥) (hfg : ∀ i ≤ n, (derivedSeries G i).FG) :
    IsPolycyclic G := by
  have hs : ∀ i ≤ n, HasCyclicSeries (derivedSeries G i) := by
    intro i hi
    apply Nat.decreasingInduction (motive := fun j _ => HasCyclicSeries (derivedSeries G j))
      (m := i) (n := n) ?_ ?_ hi
    · intro j hj hnext
      let N := (derivedSeries G (j + 1)).subgroupOf (derivedSeries G j)
      let e := Subgroup.subgroupOfEquivOfLe (derivedSeries_antitone G (Nat.le_succ j))
      have hN : IsPolycyclic N := IsPolycyclic.of_injective e.toMonoidHom e.injective hnext.polycyclic
      have hQ := derived_factor_polycyclic G j (hfg j (by omega))
      exact (isPolycyclic_extension N hN hQ).hasCyclicSeries
    · rw [hbot]
      exact HasCyclicSeries.bot
  simpa [IsPolycyclic] using hs 0 (Nat.zero_le n)

/-- The actual quotient by a finite derived level is polycyclic when the
original intermediate derived subgroups are finitely generated. -/
theorem derived_quotient_polycyclic (n : ℕ)
    (hfg : ∀ i ≤ n, (derivedSeries G i).FG) : IsPolycyclic (G ⧸ derivedSeries G n) :=
  isPolycyclic_of_derived_series_fg _ n (derived_quotient_series_eq_bot G n)
    (fun i _ => derived_quotient_levels_fg G n hfg i)

/-- Mapping a derived subgroup to the ambient group and viewing it back inside
its parent gives the same subgroup, so the constructed quotient is exact. -/
theorem mapped_derived_subgroupOf_eq (N : Subgroup G) (n : ℕ) :
    ((derivedSeries N n).map N.subtype).subgroupOf N = derivedSeries N n := by
  change ((derivedSeries N n).map N.subtype).comap N.subtype = _
  exact Subgroup.comap_map_eq_self_of_injective N.subtype_injective _

end Vtlean.Finitary
