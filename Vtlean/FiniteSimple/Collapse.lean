import Vtlean.NonVN.Series
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Short series in nonabelian simple groups

A proper penultimate term that is normal in the whole group must be
trivial. A repeated copy of the top group can be discarded. This argument
does not need finiteness or the classification of finite simple groups.
-/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Vtlean.FiniteSimple
universe u
variable {G : Type u} [Group G]

variable {B : Finset G} {K : Subgroup G} {q : ℕ}

theorem cyclic_commutative {t : G} (h : CyclicBy ⊥ ⊤ t) : IsMulCommutative G := by
  have rep (x : G) : ∃ n : ℤ, t ^ n = x := by
    obtain ⟨n, hn⟩ := h.2 x (Subgroup.mem_top x)
    exact ⟨n, inv_mul_eq_one.mp (Subgroup.mem_bot.mp hn)⟩
  refine isMulCommutative_iff.mpr ?_
  intro x y
  obtain ⟨m,rfl⟩ := rep x
  obtain ⟨n,rfl⟩ := rep y
  exact zpow_mul_comm t m n

theorem covered_full (h : Covered B ⊥ ⊤) : ∀ x, x ∈ B := by
  intro y
  obtain ⟨x,hx,_,hxy⟩ := h y (Subgroup.mem_top y)
  exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hxy)) ▸ hx

variable [IsSimpleGroup G]

/-- Any short series from the trivial group to the whole nonabelian
simple group forces its set of representatives to be the whole group. -/
theorem series_covers (hna : ¬ IsMulCommutative G) (s : Series B ⊥ K q) :
    K = ⊤ → ∀ x, x ∈ B := by
  induction s with
  | refl => exact fun h => (bot_ne_top h).elim
  | @snoc J K q prev step ih =>
    intro h
    subst K
    have hn : J.Normal := Subgroup.normalizer_eq_top_iff.mp
      (top_unique ((Subgroup.normal_subgroupOf_iff_le_normalizer step.le).mp step.normal))
    rcases hn.eq_bot_or_eq_top with hbot | htop
    · subst J
      rcases step.reps with hc | ⟨t,_,ht⟩
      · exact covered_full hc
      · exact (hna (cyclic_commutative ht)).elim
    · exact ih htop

theorem hasSeries_iff_full (hna : ¬ IsMulCommutative G) :
    HasSeries B ↔ ∀ x, x ∈ B := by
  refine ⟨?_, full_series⟩
  rintro ⟨q,s⟩
  exact series_covers hna s rfl

end Vtlean.FiniteSimple
