/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import GrowthGap.LogSquaredRelativeStatement
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Basic.Countable.Small
public import Mathlib.Basic.Countable.Basic

/-! Transfer from a small group to any universe and from a symmetric marking to
an arbitrary finite generating set. No decidability assumption on equality
is needed in the exported statements. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power
open Finset Filter Real
open scoped Pointwise

universe u
variable {G : Type u} [Group G]

/-- The marking associated with an arbitrary finite generating set. -/
def marking (A : Finset G) : Finset G := by
  classical
  exact insert 1 (A ∪ A⁻¹)

/-- The word ball, with the real radius rounded down. -/
def ball (A : Finset G) (R : ℝ) : Finset G := by
  classical
  exact (marking A)^⌊R⌋₊

theorem mark_unit (A : Finset G) : (1:G) ∈ marking A := by
  classical
  exact mem_insert_self _ _

theorem mark_sub (A : Finset G) : A ⊆ marking A := by
  classical
  exact subset_union_left.trans (subset_insert _ _)

theorem mark_inv (A : Finset G) : ∀ x ∈ marking A, x⁻¹ ∈ marking A := by
  classical
  intro x hx
  unfold marking at *
  rcases mem_insert.mp hx with rfl|hx
  · simp
  apply mem_insert_of_mem
  rcases mem_union.mp hx with ha|ha
  · exact mem_union_right _ (inv_mem_inv ha)
  obtain ⟨y,hy,rfl⟩ := mem_inv.mp ha
  exact mem_union_left _ (by simpa using hy)

theorem mark_gen (A : Finset G) (top : Subgroup.closure (A : Set G) = ⊤) :
    Subgroup.closure (marking A : Set G) = ⊤ := by
  apply top_unique
  rw [← top]
  exact Subgroup.closure_mono (show (A:Set G) ⊆ marking A from fun _ h => mark_sub A h)

/-- All generated groups here have a small model. -/
theorem countable_marking (S : Finset G) (unit : 1 ∈ S) (symm : ∀ x ∈ S, x⁻¹ ∈ S)
    (top : Subgroup.closure (S : Set G) = ⊤) : Countable G := by
  classical
  have all (x : G) : ∃ n : ℕ, x ∈ S^n := by
    have hx : x ∈ Subgroup.closure (S : Set G) := by rw [top]; trivial
    have inv (n : ℕ) : ∀ y ∈ S^n, y⁻¹ ∈ S^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro y hy
        rw [pow_succ] at hy
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hy
        rw [mul_inv_rev,pow_succ']
        exact mul_mem_mul (symm _ hb) (ih _ ha)
    refine Subgroup.closure_induction (p := fun z _ => ∃ n : ℕ, z ∈ S^n) ?_ ?_ ?_ ?_ hx
    · exact fun _ h => ⟨1,by rwa [pow_one]⟩
    · exact ⟨1,by rwa [pow_one]⟩
    · rintro a b _ _ ⟨n,ha⟩ ⟨m,hb⟩
      exact ⟨n+m,by rw [pow_add]; exact mul_mem_mul ha hb⟩
    · rintro a _ ⟨n,ha⟩
      exact ⟨n,inv n _ ha⟩
  refine Function.Surjective.countable
    (f := fun t : Σ n : ℕ, ↥(S^n) => (t.2.val:G)) ?_
  intro x
  obtain ⟨n,h⟩ := all x
  exact ⟨⟨n,⟨x,h⟩⟩,rfl⟩

/-- The interface used below for transferring every one-scale estimate. -/
def SmallCriterion (r : ℕ) (v : ℝ) : Prop :=
  ∀ (F : Type) [Group F] [DecidableEq F] (B : Finset F),
    1 ∈ B → (∀ x ∈ B, x⁻¹ ∈ B) → Subgroup.closure (B : Set F) = ⊤ →
    ((B^r).card:ℝ) ≤ exp v * B.card → Group.IsVirtuallyNilpotent F

theorem SmallCriterion.any_universe {R v : ℝ}
    (h : SmallCriterion ⌊R⌋₊ v) (A : Finset G)
    (top : Subgroup.closure (A : Set G) = ⊤)
    (cap : ((ball A R).card:ℝ) ≤ exp v * (marking A).card) :
    Group.IsVirtuallyNilpotent G := by
  classical
  let S := marking A
  have one := mark_unit A
  have symm := mark_inv A
  have gen := mark_gen A top
  let := countable_marking S one symm gen
  let F := Shrink.{0} G
  let e : F ≃* G := Shrink.mulEquiv
  let q := e.symm.toMonoidHom
  let T := S.image q
  have ot : 1 ∈ T := mem_image.mpr ⟨1,one,map_one q⟩
  have it (x : F) (hx : x ∈ T) : x⁻¹ ∈ T := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,symm _ hy,map_inv q _⟩
  have gt : Subgroup.closure (T : Set F) = ⊤ := by
    rw [show (T : Set F) = q '' (S : Set G) by simp [T], ← MonoidHom.map_closure]
    change Subgroup.closure (S:Set G) = ⊤ at gen
    rw [gen, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr (show Function.Surjective q from e.symm.surjective)]
  have ct : ((T^⌊R⌋₊).card:ℝ) ≤ exp v * T.card := by
    unfold T
    rw [← image_pow,card_image_of_injective _ (show Function.Injective q from e.symm.injective),
      card_image_of_injective _ (show Function.Injective q from e.symm.injective)]
    exact cap
  obtain ⟨N,nil,fi⟩ := h F T ot it gt ct
  let p := e.toMonoidHom
  refine ⟨N.map p, Group.nilpotent_of_mulEquiv (N.equivMapOfInjective p e.injective), ?_⟩
  exact Subgroup.FiniteIndex.map_of_surjective N (show Function.Surjective p from e.surjective)

end BGT.Gap.Power
