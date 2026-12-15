import Vtlean.Finitary.DerivedFiniteGeneration
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable

/-! # Actual derived quotients: termination and finite generation -/

namespace Vtlean.Finitary

variable (G : Type*) [Group G]

/-- The quotient by the `n`-th derived subgroup has derived length at most `n`. -/
theorem derived_quotient_series_eq_bot (n : ℕ) :
    derivedSeries (G ⧸ derivedSeries G n) n = ⊥ := by
  rw [← map_derivedSeries_eq (f := QuotientGroup.mk' (derivedSeries G n))
    (QuotientGroup.mk'_surjective _) n]
  apply (Subgroup.map_eq_bot_iff _).mpr
  simp

/-- Solvability of the genuine quotient is a proved conclusion. -/
theorem derived_quotient_solvable (n : ℕ) : Group.IsSolvable (G ⧸ derivedSeries G n) :=
  ⟨⟨n, derived_quotient_series_eq_bot G n⟩⟩

/-- Finite generation at each original derived level descends to every quotient
level; levels beyond the quotient's derived length are trivial. -/
theorem derived_quotient_levels_fg (n : ℕ)
    (hfg : ∀ i ≤ n, (derivedSeries G i).FG) :
    ∀ i, (derivedSeries (G ⧸ derivedSeries G n) i).FG := by
  intro i
  by_cases hi : i ≤ n
  · rw [← map_derivedSeries_eq (f := QuotientGroup.mk' (derivedSeries G n))
      (QuotientGroup.mk'_surjective _) i]
    exact subgroup_fg_image _ _ (hfg i hi)
  · have hle := derivedSeries_antitone (G ⧸ derivedSeries G n) (show n ≤ i by omega)
    rw [derived_quotient_series_eq_bot G n] at hle
    rw [le_bot_iff.mp hle]
    exact Subgroup.FG.bot

/-- The abelianization of every quotient derived level is finitely generated.
These are the abelian factors that still need refinement to cyclic factors. -/
theorem derived_quotient_abelianizations_fg (n : ℕ)
    (hfg : ∀ i ≤ n, (derivedSeries G i).FG) (i : ℕ) :
    Group.FG (Abelianization (derivedSeries (G ⧸ derivedSeries G n) i)) := by
  have : Group.FG (derivedSeries (G ⧸ derivedSeries G n) i) :=
    (Group.fg_iff_subgroup_fg _).mpr (derived_quotient_levels_fg G n hfg i)
  unfold Abelianization
  infer_instance

/-- The next derived subgroup, viewed inside the current one, is its commutator. -/
theorem derived_successor_subgroupOf_eq_commutator (i : ℕ) :
    (derivedSeries G (i + 1)).subgroupOf (derivedSeries G i) =
      commutator (derivedSeries G i) := by
  apply Subgroup.map_subtype_inj.mp
  rw [Subgroup.map_subgroupOf_eq_of_le (derivedSeries_antitone G (Nat.le_succ i))]
  simp only [commutator, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype, derivedSeries_succ]

/-- The actual consecutive derived factor is abelian. -/
theorem derived_factor_comm (i : ℕ)
    (a b : (derivedSeries G i) ⧸ (derivedSeries G (i + 1)).subgroupOf (derivedSeries G i)) :
    a * b = b * a := by
  let e := QuotientGroup.quotientMulEquivOfEq (derived_successor_subgroupOf_eq_commutator G i)
  apply e.injective
  rw [map_mul, map_mul]
  exact @mul_comm (Abelianization (derivedSeries G i)) _ (e a) (e b)

/-- Each actual consecutive factor is finitely generated whenever its upper level is. -/
theorem derived_factor_fg (i : ℕ) (hfg : (derivedSeries G i).FG) :
    Group.FG ((derivedSeries G i) ⧸ (derivedSeries G (i + 1)).subgroupOf (derivedSeries G i)) := by
  have : Group.FG (derivedSeries G i) := (Group.fg_iff_subgroup_fg _).mpr hfg
  infer_instance

end Vtlean.Finitary
