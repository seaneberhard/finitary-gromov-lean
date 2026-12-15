import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Vertex-transitive weighted graphs

This file formalizes the setting of Eberhard–Manners,
*Finite-dimensionality of the space of Lipschitz harmonic functions on a vertex-transitive
graph: a short proof* (2026), Section 1: a connected, locally finite, regular, weighted graph
`Γ` on which a group acts transitively by weight-preserving automorphisms.

## Main definitions

* `Vtlean.VTGraph`: the bundled structure of a connected, regular, weighted graph together
  with a vertex-transitive, weight-preserving group action.
* `Vtlean.VTGraph.ellipticity`: the ellipticity `α = max_e 1/ν(e)` of the edge weight.
-/

open scoped Finset

namespace Vtlean

/-- A *vertex-transitive weighted graph*: a connected, regular simple graph on `V`, equipped
with a symmetric edge weight `ν` that is row-stochastic at every vertex (so that it defines
the transition probabilities of a reversible nearest-neighbour random walk), together with a
group acting on `V` transitively by adjacency- and weight-preserving automorphisms.

This corresponds to the hypotheses on `(Γ, ν)` in the introduction of Eberhard–Manners. -/
structure VTGraph (V : Type*) where
  /-- The underlying simple graph. -/
  toSimpleGraph : SimpleGraph V
  /-- The graph is connected. -/
  connected : toSimpleGraph.Connected
  /-- The graph is locally finite: every vertex has finitely many neighbours. -/
  neighborSet_finite : ∀ v, (toSimpleGraph.neighborSet v).Finite
  /-- The common vertex degree `r`. -/
  degree : ℕ
  /-- The graph is regular of degree `degree`. -/
  regular : ∀ v, (toSimpleGraph.neighborSet v).ncard = degree
  /-- The edge weight function `ν : V → V → ℝ`. Its value off the edge set is irrelevant and
  fixed to be `0` (see `ν_eq_zero_of_not_adj`). -/
  ν : V → V → ℝ
  /-- The edge weight is symmetric: `ν(v, w) = ν(w, v)`. -/
  ν_symm : ∀ v w, ν v w = ν w v
  /-- The edge weight is (strictly) positive on edges. -/
  ν_pos_of_adj : ∀ ⦃v w⦄, toSimpleGraph.Adj v w → 0 < ν v w
  /-- The edge weight vanishes off the edge set. -/
  ν_eq_zero_of_not_adj : ∀ ⦃v w⦄, ¬toSimpleGraph.Adj v w → ν v w = 0
  /-- The edge weight is row-stochastic: `∑_{w ∼ v} ν(v, w) = 1` for every vertex `v`. -/
  ν_sum_one : ∀ v, ∑ᶠ w, ν v w = 1
  /-- The type of the group witnessing vertex-transitivity. -/
  Grp : Type*
  grp_group : Group Grp
  grp_action : MulAction Grp V
  /-- Group elements act by graph automorphisms. -/
  adj_smul : ∀ (g : Grp) v w, toSimpleGraph.Adj (grp_action.smul g v) (grp_action.smul g w)
      ↔ toSimpleGraph.Adj v w
  /-- Group elements preserve the edge weight. -/
  weight_smul : ∀ (g : Grp) v w, ν (grp_action.smul g v) (grp_action.smul g w) = ν v w
  /-- The action is transitive on vertices. -/
  pretransitive : @MulAction.IsPretransitive Grp V grp_action.toSMul

namespace VTGraph

variable {V : Type*} (Γ : Vtlean.VTGraph V)

instance : Group Γ.Grp := Γ.grp_group
instance : MulAction Γ.Grp V := Γ.grp_action
instance : MulAction.IsPretransitive Γ.Grp V := Γ.pretransitive

/-- Adjacency in a `VTGraph`. -/
abbrev Adj : V → V → Prop := Γ.toSimpleGraph.Adj

@[simp] lemma adj_smul' (g : Γ.Grp) (v w : V) : Γ.Adj (g • v) (g • w) ↔ Γ.Adj v w :=
  Γ.adj_smul g v w

@[simp] lemma weight_smul' (g : Γ.Grp) (v w : V) : Γ.ν (g • v) (g • w) = Γ.ν v w :=
  Γ.weight_smul g v w

/-- The support of `ν(v, ·)` is contained in the neighbours of `v`. -/
lemma support_ν_subset_neighborSet (v : V) :
    Function.support (Γ.ν v) ⊆ Γ.toSimpleGraph.neighborSet v := by
  intro w hw
  by_contra h
  exact hw (Γ.ν_eq_zero_of_not_adj h)

/-- `ν(v, ·)` has finite support, since `Γ` is locally finite. -/
lemma hasFiniteSupport_ν (v : V) : (Function.support (Γ.ν v)).Finite :=
  (Γ.neighborSet_finite v).subset (Γ.support_ν_subset_neighborSet v)

/-- The edge weight is nonnegative everywhere (not just on edges). -/
lemma ν_nonneg (v w : V) : 0 ≤ Γ.ν v w := by
  by_cases h : Γ.Adj v w
  · exact (Γ.ν_pos_of_adj h).le
  · rw [Γ.ν_eq_zero_of_not_adj h]

/-- For any `h : V → ℝ`, the function `w ↦ ν(v, w) * h(w)` has finite support. -/
lemma hasFiniteSupport_ν_mul_real (v : V) (h : V → ℝ) :
    (Function.support (fun w => Γ.ν v w * h w)).Finite := by
  apply (Γ.hasFiniteSupport_ν v).subset
  intro w hw
  simp only [Function.mem_support] at hw ⊢
  intro hν
  exact hw (by rw [hν]; ring)

/-- A canonical `Finset` of neighbours of `v`, for rewriting `finsum`s over `ν(v, ·)` as
ordinary `Finset.sum`s. -/
noncomputable def neighborFinset (v : V) : Finset V := (Γ.neighborSet_finite v).toFinset

@[simp] lemma mem_neighborFinset (v w : V) : w ∈ Γ.neighborFinset v ↔ Γ.Adj v w := by
  simp [neighborFinset]

/-- The neighbour `Finset` has cardinality equal to the common degree `r`. -/
lemma card_neighborFinset (v : V) : (Γ.neighborFinset v).card = Γ.degree := by
  rw [← Γ.regular v, neighborFinset,
    Set.ncard_eq_toFinset_card (Γ.toSimpleGraph.neighborSet v) (Γ.neighborSet_finite v)]

/-- Any `finsum` of the form `∑ᶠ w, ν(v,w) * h(w)` (real-valued) equals the `Finset.sum` over
the (finite) neighbour set of `v`. -/
lemma finsum_ν_mul_real_eq_sum (v : V) (h : V → ℝ) :
    (∑ᶠ w, Γ.ν v w * h w) = ∑ w ∈ Γ.neighborFinset v, Γ.ν v w * h w := by
  apply finsum_eq_finsetSum_of_support_subset
  intro w hw
  simp only [Function.mem_support] at hw
  simp only [Finset.mem_coe, Γ.mem_neighborFinset]
  by_contra hadj
  exact hw (by rw [Γ.ν_eq_zero_of_not_adj hadj]; ring)

/-- `∑ᶠ w, ν(v,w)` equals the `Finset.sum` over the (finite) neighbour set of `v`. -/
lemma finsum_ν_eq_sum (v : V) : (∑ᶠ w, Γ.ν v w) = ∑ w ∈ Γ.neighborFinset v, Γ.ν v w := by
  apply finsum_eq_finsetSum_of_support_subset
  intro w hw
  simp only [Function.mem_support] at hw
  simp only [Finset.mem_coe, Γ.mem_neighborFinset]
  by_contra hadj
  exact hw (Γ.ν_eq_zero_of_not_adj hadj)

/-- The row-stochasticity condition `∑_{w ∼ v} ν(v,w) = 1`, as a `Finset.sum`. -/
lemma ν_sum_one_finset (v : V) : (∑ w ∈ Γ.neighborFinset v, Γ.ν v w) = 1 := by
  rw [← Γ.finsum_ν_eq_sum v]
  exact Γ.ν_sum_one v

/-- The ellipticity of the edge weight: `α = sup_{v ∼ w} 1 / ν(v, w)`. -/
noncomputable def ellipticity : ℝ :=
  sSup {x : ℝ | ∃ v w, Γ.Adj v w ∧ x = (Γ.ν v w)⁻¹}

/-- By vertex-transitivity, every possible value of `1 / ν(v, w)` over edges `vw` already
occurs among the (finitely many) edges at a single fixed vertex `v₀`; in particular the
defining set of `ellipticity` is bounded above. -/
lemma bddAbove_ellipticity_set (v₀ : V) :
    BddAbove {x : ℝ | ∃ v w, Γ.Adj v w ∧ x = (Γ.ν v w)⁻¹} := by
  rcases (Γ.neighborFinset v₀).eq_empty_or_nonempty with he | hne
  · refine ⟨0, ?_⟩
    rintro x ⟨v, w, hadj, rfl⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ.Grp v v₀
    have : g • w ∈ Γ.neighborFinset v₀ := by
      rw [Γ.mem_neighborFinset]
      rw [← hg]
      exact (Γ.adj_smul' g v w).mpr hadj
    rw [he] at this
    simp at this
  · refine ⟨(Γ.neighborFinset v₀).sup' hne (fun u => (Γ.ν v₀ u)⁻¹), ?_⟩
    rintro x ⟨v, w, hadj, rfl⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ.Grp v v₀
    have hmem : g • w ∈ Γ.neighborFinset v₀ := by
      rw [Γ.mem_neighborFinset, ← hg]
      exact (Γ.adj_smul' g v w).mpr hadj
    have heq : Γ.ν v w = Γ.ν v₀ (g • w) := by rw [← Γ.weight_smul' g v w, hg]
    rw [heq]
    exact Finset.le_sup' (fun u => (Γ.ν v₀ u)⁻¹) hmem

/-- The edge weight is bounded below, edge-wise, by the reciprocal of the ellipticity:
`1 / ν(v, w) ≤ α` whenever `v ∼ w`. -/
lemma inv_ν_le_ellipticity {v w : V} (h : Γ.Adj v w) : (Γ.ν v w)⁻¹ ≤ Γ.ellipticity :=
  le_csSup (Γ.bddAbove_ellipticity_set v) ⟨v, w, h, rfl⟩

/-- The ellipticity is always nonnegative. -/
lemma ellipticity_nonneg : 0 ≤ Γ.ellipticity := by
  rcases Set.eq_empty_or_nonempty {x : ℝ | ∃ v w, Γ.Adj v w ∧ x = (Γ.ν v w)⁻¹} with he | hne
  · rw [ellipticity, he, Real.sSup_empty]
  · obtain ⟨x, v, w, hadj, hxeq⟩ := hne
    refine le_trans (hxeq ▸ inv_nonneg.mpr (Γ.ν_nonneg v w)) ?_
    exact le_csSup (Γ.bddAbove_ellipticity_set v) ⟨v, w, hadj, hxeq⟩

end VTGraph

end Vtlean
