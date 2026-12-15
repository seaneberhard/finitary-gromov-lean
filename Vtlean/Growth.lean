import Vtlean.WeightedGraph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Basic

/-!
# Balls and growth

This file formalizes Eberhard–Manners, Section 1: the ball-volume function `b` of a
`Vtlean.VTGraph` and its *weakly polynomial growth degree*
`d = liminf_{n → ∞} (log b(n) / log n)`.

## Main definitions

* `Vtlean.VTGraph.ball`: the closed ball `B_Γ(v, n)` of radius `n` around `v`.
* `Vtlean.VTGraph.b`: the ball-volume function `b(v, n) = |B_Γ(v, n)|`.
* `Vtlean.VTGraph.growthDegree`: the weakly polynomial growth degree at `v`,
  `d(v) = liminf_{n → ∞} (log b(v, n) / log n) : EReal`.
-/

open scoped Topology

namespace Vtlean.VTGraph

variable {V : Type*} (Γ : Vtlean.VTGraph V)

/-- Graph distance is invariant under the vertex-transitivity group action. -/
lemma dist_smul (g : Γ.Grp) (v w : V) :
    Γ.toSimpleGraph.dist (g • v) (g • w) = Γ.toSimpleGraph.dist v w := by
  have hle : ∀ (h : Γ.Grp) (a b : V),
      Γ.toSimpleGraph.dist (h • a) (h • b) ≤ Γ.toSimpleGraph.dist a b := by
    intro h a b
    obtain ⟨p, hp⟩ := Γ.connected.exists_walk_length_eq_dist a b
    let φ : Γ.toSimpleGraph →g Γ.toSimpleGraph := ⟨fun x => h • x, fun hadj => (Γ.adj_smul h _ _).mpr hadj⟩
    have hle' := SimpleGraph.dist_le (p.map φ)
    rwa [SimpleGraph.Walk.length_map, hp] at hle'
  refine le_antisymm (hle g v w) ?_
  have := hle g⁻¹ (g • v) (g • w)
  rwa [inv_smul_smul, inv_smul_smul] at this

/-- The closed ball of radius `n` around `v`: vertices at graph distance at most `n`. -/
def ball (v : V) (n : ℕ) : Set V := {w | Γ.toSimpleGraph.dist v w ≤ n}

/-- Balls are equivariant under the vertex-transitivity group action. -/
lemma ball_smul (g : Γ.Grp) (v : V) (n : ℕ) :
    Γ.ball (g • v) n = (fun w => g • w) '' Γ.ball v n := by
  ext w
  simp only [ball, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hw
    refine ⟨g⁻¹ • w, ?_, smul_inv_smul g w⟩
    have hd : Γ.toSimpleGraph.dist (g • v) w = Γ.toSimpleGraph.dist v (g⁻¹ • w) := by
      have := Γ.dist_smul g v (g⁻¹ • w)
      rwa [smul_inv_smul] at this
    rw [← hd]
    exact hw
  · rintro ⟨x, hx, rfl⟩
    rwa [Γ.dist_smul]

/-- Balls are finite: `Γ` is locally finite, so a shortest path to any `w ∈ B_Γ(v, n+1)` either
stays within `B_Γ(v, n)` or has a last step from some `u ∈ B_Γ(v, n)`. -/
lemma ball_finite (v : V) (n : ℕ) : (Γ.ball v n).Finite := by
  induction n with
  | zero =>
      apply Set.Finite.subset (Set.finite_singleton v)
      intro w hw
      simp only [ball, Set.mem_ofPred_eq, Nat.le_zero] at hw
      obtain ⟨p, hp⟩ := (Γ.connected.preconnected v w).exists_walk_length_eq_dist
      rw [hw] at hp
      exact Set.mem_singleton_iff.mpr (SimpleGraph.Walk.length_eq_zero_iff.mp hp).eq.symm

  | succ n ih =>
      apply Set.Finite.subset (ih.union (Set.Finite.biUnion ih (fun u _ => Γ.neighborSet_finite u)))
      intro w hw
      simp only [ball, Set.mem_ofPred_eq] at hw
      by_cases h : Γ.toSimpleGraph.dist v w ≤ n
      · exact Or.inl h
      · right
        have hne0 : Γ.toSimpleGraph.dist v w ≠ 0 := fun h0 => h (h0 ▸ Nat.zero_le n)
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_dist_ne_zero hne0
        have hnotnil : ¬ p.Nil := by
          intro hnil
          exact hne0 (hp ▸ SimpleGraph.Walk.length_eq_zero_iff.mpr hnil)
        set u := p.penultimate with hu_def
        have hadj : Γ.toSimpleGraph.Adj u w := p.adj_penultimate hnotnil
        have hlen_eq : Γ.toSimpleGraph.dist v w = n + 1 := le_antisymm hw (Nat.not_le.mp h)
        have hdistu : Γ.toSimpleGraph.dist v u ≤ n := by
          have h1 : Γ.toSimpleGraph.dist v u ≤ p.dropLast.length :=
            SimpleGraph.dist_le p.dropLast
          rw [p.length_dropLast, hp, hlen_eq] at h1
          simpa using h1
        rw [Set.mem_iUnion₂]
        exact ⟨u, hdistu, hadj⟩

include Γ in
/-- `Γ`'s vertex set is countable: it is covered by the (finite) balls around any fixed
basepoint, since `Γ` is connected. -/
lemma countable (v0 : V) : Countable V := by
  have hcov : (Set.univ : Set V) = ⋃ n : ℕ, Γ.ball v0 n := by
    ext w
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    refine ⟨Γ.toSimpleGraph.dist v0 w, ?_⟩
    show Γ.toSimpleGraph.dist v0 w ≤ Γ.toSimpleGraph.dist v0 w
    exact le_refl _
  have hc : (Set.univ : Set V).Countable := by
    rw [hcov]
    exact Set.countable_iUnion (fun n => (Γ.ball_finite v0 n).countable)
  exact Set.countable_univ_iff.mp hc

/-- The ball-volume function `b(v, n) = |B_Γ(v, n)|`. -/
noncomputable def b (v : V) (n : ℕ) : ℕ := (Γ.ball v n).ncard

/-- The ball volume is invariant under the vertex-transitivity group action. -/
lemma b_smul (g : Γ.Grp) (v : V) (n : ℕ) : Γ.b (g • v) n = Γ.b v n := by
  show (Γ.ball (g • v) n).ncard = (Γ.ball v n).ncard
  rw [Γ.ball_smul g v n]
  exact Set.ncard_image_of_injective _ (MulAction.injective g)

/-- By vertex-transitivity, the ball volume `b(v, n)` does not depend on the basepoint `v`. -/
lemma b_indep_of_basepoint (v w : V) (n : ℕ) : Γ.b v n = Γ.b w n := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ.Grp v w
  rw [← hg, Γ.b_smul]

/-- The weakly polynomial growth degree of `Γ` at the basepoint `v`,
`d(v) = liminf_{n → ∞} (log b(v, n) / log n)`.

By vertex-transitivity (`Vtlean.VTGraph.growthDegree_indep_of_basepoint`), this does not
depend on the choice of `v`. -/
noncomputable def growthDegree (v : V) : EReal :=
  Filter.liminf (fun n : ℕ => (Real.log (Γ.b v n) : EReal) / (Real.log n : EReal))
    Filter.atTop

/-- By vertex-transitivity, the weakly polynomial growth degree does not depend on the
basepoint `v`. -/
lemma growthDegree_indep_of_basepoint (v w : V) : Γ.growthDegree v = Γ.growthDegree w := by
  unfold growthDegree
  congr 1
  funext n
  rw [Γ.b_indep_of_basepoint v w n]

end Vtlean.VTGraph
