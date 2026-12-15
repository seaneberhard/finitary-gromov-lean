import Vtlean.Finitary.FiniteCellSubgroup
import Vtlean.Finitary.BoundedNormalClosure
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Normal subgroups from finite metric covers

The finite-cell subgroup is promoted to its actual normal closure using the
proved generalized Milnor theorem. The witnesses for every generator retain
the pair of points in a common cell and the bounded conjugator.
-/

open scoped Pointwise

namespace Vtlean.Finitary

variable {G : Type*} [Group G] [DecidableEq G]

/-- Bounded conjugation preserves symmetry of the original set. -/
theorem boundedConjugates_inv_mem (S : Finset G) (T : Set G)
    (hsymT : ∀ t ∈ T, t⁻¹ ∈ T) {n : ℕ} {x : G}
    (hx : x ∈ boundedConjugates S T n) : x⁻¹ ∈ boundedConjugates S T n := by
  obtain ⟨g, hg, t, ht, rfl⟩ := hx
  refine ⟨g, hg, t⁻¹, hsymT t ht, ?_⟩
  simp only [mul_inv_rev, inv_inv, mul_assoc]

/-- Finite cells give a normal subgroup of bounded index and bounded symmetric generators.
The volume and radius hypotheses are exactly the independent Milnor inputs. -/
theorem exists_short_normal_subgroup_of_cells {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset G) (c : G → ι) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {R m : ℕ}
    (hrad : m * (m + 2 * Fintype.card ι + 2) ≤ R)
    (hvol : (wordBall S R).card < 2 ^ m) :
    ∃ i ≤ Fintype.card ι, ∃ U V : Finset G,
      U = cellQuotients S c i ∪ (cellQuotients S c i)⁻¹ ∧
      (V : Set G) = boundedConjugates S (U : Set G) (m - 1) ∧
      Subgroup.closure (V : Set G) = Subgroup.normalClosure (U : Set G) ∧
      (∀ v ∈ V, v⁻¹ ∈ V) ∧
      V ⊆ wordBall S (2 * Fintype.card ι + 1 + 2 * (m - 1)) ∧
      (Subgroup.closure (V : Set G)).Normal ∧
      (Subgroup.closure (V : Set G)).FiniteIndex ∧
      (Subgroup.closure (V : Set G)).index ≤ Fintype.card ι := by
  obtain ⟨i, hi, U, hU, hsymU, hballU, hfiniteU, hindexU⟩ :=
    exists_short_finiteIndex_subgroup_of_cells S c hsym hgen
  have hrad' : m * (m + (2 * i + 1) + 1) ≤ R := by
    apply le_trans (Nat.mul_le_mul_left m (by omega)) hrad
  obtain ⟨V, hV, hclosureV, hballV⟩ := generalized_milnor_finite_generators S (U : Set G)
    hsym hgen (L := 2 * i + 1) (fun _ hx => hballU hx) hrad' hvol
  have hsymV : ∀ v ∈ V, v⁻¹ ∈ V := by
    intro v hv
    have hv' : v ∈ boundedConjugates S (U : Set G) (m - 1) := by
      rw [← hV]; exact hv
    have hinv := boundedConjugates_inv_mem S (U : Set G) hsymU hv'
    rw [← hV] at hinv
    exact hinv
  have hle : Subgroup.closure (U : Set G) ≤ Subgroup.closure (V : Set G) := by
    rw [hclosureV]
    exact (Subgroup.closure_le _).mpr Subgroup.subset_normalClosure
  let := hfiniteU
  refine ⟨i, hi, U, V, hU, hV, hclosureV, hsymV, ?_, ?_,
    Subgroup.finiteIndex_of_le hle, (Subgroup.index_antitone hle).trans hindexU⟩
  · exact fun _ hx => wordBall_mono S (by omega) (hballV hx)
  · rw [hclosureV]
    infer_instance

omit [Group G] [DecidableEq G] in
/-- Choose a cell for each point of a covered image; a common cell bounds pairwise distance. -/
theorem exists_cell_assignment_of_metric_cover {X : Type*} [PseudoMetricSpace X]
    (f : G → X) (C : Finset X) {ε : ℝ}
    (hcover : ∀ g : G, ∃ x ∈ C, dist (f g) x ≤ ε) :
    ∃ c : G → C, ∀ a b, c a = c b → dist (f a) (f b) ≤ 2 * ε := by
  classical
  have hex (g : G) : ∃ x : C, dist (f g) x.val ≤ ε := by
    obtain ⟨x, hx, hd⟩ := hcover g
    exact ⟨⟨x, hx⟩, hd⟩
  let c (g : G) : C := Classical.choose (hex g)
  have hc (g : G) : dist (f g) (c g).val ≤ ε := Classical.choose_spec (hex g)
  refine ⟨c, ?_⟩
  intro a b hab
  have hb : dist (f b) (c a).val ≤ ε := by rw [hab]; exact hc b
  linarith [dist_triangle_right (f a) (f b) (c a).val, hc a]

/-- The geometric-to-group interface of the box principle. Each final generator
is a short conjugate of a quotient (or its inverse) of two points whose images
are at distance at most `2ε`. The quantitative metric covering bound remains
an input; the subgroup, finite index, symmetry, and short generators are proved. -/
theorem exists_short_normal_subgroup_of_metric_cover {X : Type*} [PseudoMetricSpace X]
    (S : Finset G) (f : G → X) (C : Finset X) {ε : ℝ}
    (hcover : ∀ g : G, ∃ x ∈ C, dist (f g) x ≤ ε)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R m : ℕ} (hrad : m * (m + 2 * C.card + 2) ≤ R)
    (hvol : (wordBall S R).card < 2 ^ m) :
    ∃ i ≤ C.card, ∃ V : Finset G,
      (∀ v ∈ V, v⁻¹ ∈ V) ∧ V ⊆ wordBall S (2 * C.card + 1 + 2 * (m - 1)) ∧
      (Subgroup.closure (V : Set G)).Normal ∧
      (Subgroup.closure (V : Set G)).FiniteIndex ∧
      (Subgroup.closure (V : Set G)).index ≤ C.card ∧
      ∀ v ∈ V, ∃ g ∈ wordBall S (m - 1),
        ∃ a ∈ wordBall S i, ∃ b ∈ wordBall S (i + 1),
          dist (f a) (f b) ≤ 2 * ε ∧
          (v = g * (a⁻¹ * b) * g⁻¹ ∨ v = g * (a⁻¹ * b)⁻¹ * g⁻¹) := by
  classical
  obtain ⟨c, hc⟩ := exists_cell_assignment_of_metric_cover f C hcover
  have hrad' : m * (m + 2 * Fintype.card C + 2) ≤ R := by simpa using hrad
  obtain ⟨i, hi, U, V, hU, hV, _, hsymV, hballV, hnormal, hfinite, hindex⟩ :=
    exists_short_normal_subgroup_of_cells S c hsym hgen hrad' hvol
  refine ⟨i, by simpa using hi, V, hsymV, by simpa using hballV, hnormal, hfinite,
    by simpa using hindex, ?_⟩
  intro v hv
  have hv' : v ∈ boundedConjugates S (U : Set G) (m - 1) := by rw [← hV]; exact hv
  obtain ⟨g, hg, t, ht, rfl⟩ := hv'
  have ht' : t ∈ cellQuotients S c i ∪ (cellQuotients S c i)⁻¹ := by rw [← hU]; exact ht
  rcases Finset.mem_union.mp ht' with ht' | ht'
  · obtain ⟨a, ha, b, hb, hab, rfl⟩ := (mem_cellQuotients S c i t).mp ht'
    exact ⟨g, hg, a, ha, b, hb, hc a b hab, Or.inl rfl⟩
  · have htinv : t⁻¹ ∈ cellQuotients S c i := by simpa using Finset.inv_mem_inv ht'
    obtain ⟨a, ha, b, hb, hab, heq⟩ := (mem_cellQuotients S c i t⁻¹).mp htinv
    refine ⟨g, hg, a, ha, b, hb, hc a b hab, Or.inr ?_⟩
    rw [heq, inv_inv]

end Vtlean.Finitary
