import Vtlean.NonVN.Cayley
import Vtlean.NonVN.Shrink
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Cayley diameter for an arbitrary finite marking

Mathlib's undirected Cayley graph includes inverse steps and ignores loops.
Relate its actual diameter to the word balls of the short-series theorem.
All radius comparisons include the endpoint.
-/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Vtlean.FiniteSimple
universe u
variable {G : Type u} [Group G]

variable {S : Finset G} {R : ℝ}

/-- Symmetrizing and removing the identity leaves the graph unchanged. -/
theorem cayley_symmMark (S : Finset G) :
    SimpleGraph.mulCayley (symmMark S : Set G) = SimpleGraph.mulCayley (S : Set G) := by
  classical
  rw [symmMark, Finset.coe_erase, SimpleGraph.mulCayley_erase_one, Finset.coe_union,
    Finset.coe_inv, SimpleGraph.mulCayley_union, SimpleGraph.mulCayley_inv, sup_idem]

variable [Nontrivial G]

theorem marking (hs : Subgroup.closure (S : Set G) = ⊤) : Marking (symmMark S) := by
  have h := symmMark_gen hs
  refine ⟨h, symmMark_inv S, by simp, ?_⟩
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.coe_empty, Subgroup.closure_empty] at h
  exact bot_ne_top h

theorem connected (hs : Subgroup.closure (S : Set G) = ⊤) :
    (SimpleGraph.mulCayley (S : Set G)).Connected := by
  rw [← cayley_symmMark S]
  exact (marking hs).connected

theorem dist_iff (hs : Subgroup.closure (S : Set G) = ⊤) (x y : G) (hr : 0 ≤ R) :
    ((SimpleGraph.mulCayley (S : Set G)).dist x y : ℝ) ≤ R ↔ x⁻¹ * y ∈ ball S R := by
  rw [← cayley_symmMark S, ← symmMark_ball S R]
  exact (marking hs).distance_iff x y hr

variable [Finite G]

/-- The diameter is the first radius at which the word ball covers G. -/
theorem diam_le_iff (hs : Subgroup.closure (S : Set G) = ⊤) (hr : 0 ≤ R) :
    ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤ R ↔ ∀ x, x ∈ ball S R := by
  constructor
  · intro hd x
    have hfin := SimpleGraph.connected_iff_ediam_ne_top.mp (connected hs)
    have h := (dist_iff hs 1 x hr).mp ((Nat.cast_le.mpr (SimpleGraph.dist_le_diam hfin)).trans hd)
    simpa using h
  · intro hf
    obtain ⟨x,y,h⟩ := SimpleGraph.exists_dist_eq_diam (G := SimpleGraph.mulCayley (S : Set G))
    rw [← h]
    exact (dist_iff hs x y hr).mpr (hf _)

theorem diam_pos (hs : Subgroup.closure (S : Set G) = ⊤) :
    1 ≤ (SimpleGraph.mulCayley (S : Set G)).diam :=
  Nat.pos_of_ne_zero (SimpleGraph.connected_iff_diam_ne_zero.mp (connected hs))

theorem diam_lt_order (hs : Subgroup.closure (S : Set G) = ⊤) :
    (SimpleGraph.mulCayley (S : Set G)).diam < Nat.card G := by
  let := Fintype.ofFinite G
  obtain ⟨x,y,h⟩ := SimpleGraph.exists_dist_eq_diam (G := SimpleGraph.mulCayley (S : Set G))
  obtain ⟨p,hp,hl⟩ := (connected hs).exists_path_of_dist x y
  rw [← h, ← hl, Nat.card_eq_fintype_card]
  exact hp.length_lt

theorem card_at_diam (hs : Subgroup.closure (S : Set G) = ⊤) :
    (ball S (SimpleGraph.mulCayley (S : Set G)).diam).card = Nat.card G := by
  have hf := (diam_le_iff hs (Nat.cast_nonneg _)).mp le_rfl
  have hu : (ball S (SimpleGraph.mulCayley (S : Set G)).diam : Set G) = Set.univ :=
    Set.eq_univ_of_forall hf
  rw [← Set.ncard_coe_finset, hu, Set.ncard_univ]

end Vtlean.FiniteSimple
