import Vtlean.Finitary.WordBalls
import Vtlean.WeightedGraph
import Vtlean.Growth
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# The concrete Cayley graph as a weighted vertex-transitive graph

Edges are right multiplication by a generator; left multiplication supplies
vertex transitivity. Identity generators are removed before this construction.
-/

namespace Vtlean.Finitary

open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

@[simp] theorem wordBall_erase_one (S : Finset G) (n : ℕ) :
    wordBall (S.erase 1) n = wordBall S n := by
  simp [wordBall]

theorem symmetric_erase_one (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∀ s ∈ S.erase 1, s⁻¹ ∈ S.erase 1 := by
  intro s hs
  obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hs
  exact Finset.mem_erase.mpr ⟨by simpa using hne, hsym s hs⟩

theorem closure_erase_one (S : Finset G) :
    Subgroup.closure (S.erase 1 : Set G) = Subgroup.closure (S : Set G) := by
  apply le_antisymm
  · exact Subgroup.closure_mono (by intro x hx; exact Finset.mem_of_mem_erase hx)
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    by_cases h : x = 1
    · simp [h]
    · exact Subgroup.subset_closure (Finset.mem_erase.mpr ⟨h, hx⟩)

theorem erase_one_nonempty_of_proper_ball (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (R : ℕ) (hproper : ∃ g : G, g ∉ wordBall S R) : (S.erase 1).Nonempty := by
  by_contra h
  have hempty := Finset.not_nonempty_iff_eq_empty.mp h
  obtain ⟨g, hg⟩ := hproper
  obtain ⟨n, hn⟩ := exists_mem_wordBall (S.erase 1) (symmetric_erase_one S hsym)
    (by rw [closure_erase_one, hgen]) g
  have hgone : g = 1 := by simpa [wordBall, hempty] using hn
  exact hg (hgone ▸ wordBall_one_mem S R)

def cayleySimpleGraph (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S) : SimpleGraph G where
  Adj x y := x⁻¹ * y ∈ S
  symm := ⟨by intro x y h; simpa using hsym (x⁻¹ * y) h⟩
  loopless := ⟨by intro x; simpa using h1⟩

omit [DecidableEq G] in
@[simp] theorem cayley_adj (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S) (x y : G) :
    (cayleySimpleGraph S hsym h1).Adj x y ↔ x⁻¹ * y ∈ S := Iff.rfl

theorem cayley_neighborSet (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S) (x : G) :
    (cayleySimpleGraph S hsym h1).neighborSet x = (S.image (x * ·) : Set G) := by
  ext y
  simp only [SimpleGraph.mem_neighborSet, cayley_adj, Finset.mem_coe, Finset.mem_image]
  constructor
  · intro h; exact ⟨x⁻¹ * y, h, by simp⟩
  · rintro ⟨s, hs, rfl⟩; simpa using hs

theorem cayley_walk_of_mem_wordBall (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (x : G) {n : ℕ} {g : G} (hg : g ∈ wordBall S n) :
    ∃ p : (cayleySimpleGraph S hsym h1).Walk x (x * g), p.length ≤ n := by
  induction n generalizing g with
  | zero =>
      have : g = 1 := by simpa using hg
      subst g
      exact ⟨SimpleGraph.Walk.nil.copy rfl (mul_one x).symm, by simp⟩
  | succ n ih =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (show g ∈ wordBall S n * insert 1 S by
        simpa [wordBall, pow_succ] using hg)
      obtain ⟨p, hp⟩ := ih ha
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨p.copy rfl (by simp), by simpa using hp.trans (Nat.le_succ n)⟩
      · have hadj : (cayleySimpleGraph S hsym h1).Adj (x * a) (x * (a * b)) := by
          simpa [mul_assoc] using hb
        exact ⟨p.concat hadj, by simpa using Nat.succ_le_succ hp⟩

theorem cayley_connected (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : (cayleySimpleGraph S hsym h1).Connected := by
  constructor
  intro x y
  obtain ⟨n, hn⟩ := exists_mem_wordBall S hsym hgen (x⁻¹ * y)
  obtain ⟨p, _⟩ := cayley_walk_of_mem_wordBall S hsym h1 x hn
  exact ⟨by simpa using p⟩

/-- Every graph walk gives a word of at most its length, in the same orientation. -/
theorem cayley_walk_mem_wordBall (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    {x y : G} (p : (cayleySimpleGraph S hsym h1).Walk x y) :
    x⁻¹ * y ∈ wordBall S p.length := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
      have hs : x⁻¹ * y ∈ wordBall S 1 := by simpa [wordBall] using Finset.mem_insert_of_mem h
      have hm := wordBall_mul_mem S hs ih
      simpa [mul_assoc, Nat.add_comm] using hm

theorem cayley_dist_eq_wordLength (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x y : G) :
    (cayleySimpleGraph S hsym h1).dist x y = wordLength S hsym hgen (x⁻¹ * y) := by
  apply Nat.le_antisymm
  · obtain ⟨p, hp⟩ := cayley_walk_of_mem_wordBall S hsym h1 x (mem_wordBall_length S hsym hgen (x⁻¹ * y))
    simpa using (SimpleGraph.dist_le p).trans hp
  · obtain ⟨p, hp⟩ := (cayley_connected S hsym h1 hgen).exists_walk_length_eq_dist x y
    exact (wordLength_le_iff S hsym hgen _ _).mpr (hp ▸ cayley_walk_mem_wordBall S hsym h1 p)

noncomputable def cayleyWeight (S : Finset G) (x y : G) : ℝ :=
  if x⁻¹ * y ∈ S then (S.card : ℝ)⁻¹ else 0

theorem cayleyWeight_generator (S : Finset G) (x : G) {s : G} (hs : s ∈ S) :
    cayleyWeight S x (x * s) = (S.card : ℝ)⁻¹ := by simp [cayleyWeight, hs]

theorem cayleyWeight_sum (S : Finset G) (hS : S.Nonempty) (x : G) :
    ∑ᶠ y, cayleyWeight S x y = 1 := by
  have hsupport : Function.support (cayleyWeight S x) ⊆ (S.image (x * ·) : Set G) := by
    intro y hy
    have hs : x⁻¹ * y ∈ S := by
      by_contra h
      exact hy (by simp [cayleyWeight, h])
    exact Finset.mem_image.mpr ⟨x⁻¹ * y, hs, by simp⟩
  rw [finsum_eq_finsetSum_of_support_subset _ hsupport, Finset.sum_image]
  · have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
    have he : ∑ s ∈ S, cayleyWeight S x (x * s) = ∑ _s ∈ S, (S.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl (fun s hs => cayleyWeight_generator S x hs)
    rw [he]
    simp [hc]
  · intro a _ b _ h; exact mul_left_cancel h

/-- Uniform edge weights with the original generator cardinality; this is used
only after excluding the identity generator. -/
noncomputable def cayleyVTGraph (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : Vtlean.VTGraph G where
  toSimpleGraph := cayleySimpleGraph S hsym h1
  connected := cayley_connected S hsym h1 hgen
  neighborSet_finite x := by rw [cayley_neighborSet]; exact Finset.finite_toSet _
  degree := S.card
  regular x := by
    rw [cayley_neighborSet, Set.ncard_coe_finset]
    exact Finset.card_image_of_injective _ (mul_right_injective x)
  ν := cayleyWeight S
  ν_symm x y := by
    have hmem : x⁻¹ * y ∈ S ↔ y⁻¹ * x ∈ S :=
      ⟨fun h => by simpa using hsym _ h, fun h => by simpa using hsym _ h⟩
    simp only [cayleyWeight, hmem]
  ν_pos_of_adj := by
    intro x y h
    have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
    change x⁻¹ * y ∈ S at h
    rw [cayleyWeight, ite_eq_left h]
    exact inv_pos.mpr hc
  ν_eq_zero_of_not_adj := by
    intro x y h
    change x⁻¹ * y ∉ S at h
    exact ite_eq_right h
  ν_sum_one := cayleyWeight_sum S hS
  Grp := G
  grp_group := inferInstance
  grp_action := Monoid.toMulAction G
  adj_smul g x y := by
    change (g * x)⁻¹ * (g * y) ∈ S ↔ x⁻¹ * y ∈ S
    simp [mul_assoc]
  weight_smul g x y := by
    change cayleyWeight S (g * x) (g * y) = cayleyWeight S x y
    simp [cayleyWeight, mul_assoc]
  pretransitive := inferInstance

theorem cayleyVTGraph_ball (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    (cayleyVTGraph S hS hsym h1 hgen).ball 1 n = (wordBall S n : Set G) := by
  ext y
  change (cayleySimpleGraph S hsym h1).dist 1 y ≤ n ↔ _
  rw [cayley_dist_eq_wordLength S hsym h1 hgen]
  simpa using wordLength_le_iff S hsym hgen y n

theorem cayleyVTGraph_volume (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    (cayleyVTGraph S hS hsym h1 hgen).b 1 n = (wordBall S n).card := by
  rw [Vtlean.VTGraph.b, cayleyVTGraph_ball, Set.ncard_coe_finset]

end Vtlean.Finitary
