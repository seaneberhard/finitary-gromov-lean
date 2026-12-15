import Vtlean.FiniteSimple.Forms
import Vtlean.FiniteSimple.Subpolynomial

/-!
# The maximum diameter over all generating sets

The supremum is attained, so the same numerical bound holds for the
group diameter when defined using a worst choice of generators.
-/

open Real
noncomputable section
namespace Vtlean.FiniteSimple
universe u

/-- The undirected Cayley diameter maximized over all generating sets. -/
def maxDiameter (G : Type u) [Group G] [Finite G] : ℕ :=
  sSup ((fun S : Set G => (SimpleGraph.mulCayley S).diam) ''
    {S : Set G | Subgroup.closure S = ⊤})

variable {G : Type u} [Group G] [Finite G]

theorem maxDiameter_spec (G : Type u) [Group G] [Finite G] :
    IsGreatest ((fun S : Set G => (SimpleGraph.mulCayley S).diam) ''
      {S : Set G | Subgroup.closure S = ⊤}) (maxDiameter G) := by
  let f := fun S : Set G => (SimpleGraph.mulCayley S).diam
  let gen := {S : Set G | Subgroup.closure S = ⊤}
  have hne : gen.Nonempty := ⟨Set.univ, Subgroup.closure_univ⟩
  have hb : BddAbove (f '' gen) := ((Set.toFinite gen).image f).bddAbove
  exact ⟨Nat.sSup_mem (hne.image f) hb, fun _ h => le_csSup hb h⟩

theorem diam_le_maxDiameter {S : Set G} (hs : Subgroup.closure S = ⊤) :
    (SimpleGraph.mulCayley S).diam ≤ maxDiameter G :=
  (maxDiameter_spec G).2 ⟨S, hs, rfl⟩

theorem exists_maxDiameter (G : Type u) [Group G] [Finite G] :
    ∃ S : Set G, Subgroup.closure S = ⊤ ∧ (SimpleGraph.mulCayley S).diam = maxDiameter G :=
  (maxDiameter_spec G).1

theorem exists_maxDiameter_finset (G : Type u) [Group G] [Finite G] :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      (SimpleGraph.mulCayley (S : Set G)).diam = maxDiameter G := by
  obtain ⟨S, hs, hd⟩ := exists_maxDiameter G
  have hf : S.Finite := Set.toFinite S
  exact ⟨hf.toFinset, by rwa [hf.coe_toFinset], by rwa [hf.coe_toFinset]⟩

variable [IsSimpleGroup G]

/-- The logarithmic estimate for the maximum, with the same coefficient. -/
theorem diameter_max (hna : ¬ IsMulCommutative G) :
    log (maxDiameter G : ℝ) ≤
      exp 4500000 * √(log (Nat.card G : ℝ)) * (log (exp 1 + log (Nat.card G : ℝ)))^2 := by
  obtain ⟨S, hs, hd⟩ := exists_maxDiameter G
  rw [← hd]
  exact (growth_and_diameter_words hna S hs).2

/-- The diameter itself is bounded uniformly, even after maximizing. -/
theorem diameter_max_exp (hna : ¬ IsMulCommutative G) :
    (maxDiameter G : ℝ) ≤
      exp (exp 4500000 * √(log (Nat.card G : ℝ)) * (log (exp 1 + log (Nat.card G : ℝ)))^2) := by
  obtain ⟨S, hs, hd⟩ := exists_maxDiameter_finset G
  rw [← hd]
  exact diameter_exp hna hs

theorem diameter_max_subpolynomial (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {G : Type u} [Group G] [Finite G] [IsSimpleGroup G],
      ¬ IsMulCommutative G → N ≤ Nat.card G →
        (maxDiameter G : ℝ) ≤ (Nat.card G : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := diameter_subpolynomial.{u} ε he
  refine ⟨N, ?_⟩
  intro G _ _ _ hna hn
  obtain ⟨S, hs, hd⟩ := exists_maxDiameter_finset G
  rw [← hd]
  exact hN hna hn S hs

end Vtlean.FiniteSimple
