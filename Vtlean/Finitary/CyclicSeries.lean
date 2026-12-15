import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # Finite subnormal series with cyclic factors

The inductive definition records actual nested subgroups, normality inside the
next subgroup, and cyclicity of the actual quotient at every step.
-/

namespace Vtlean.Finitary

variable {G : Type*} [Group G]

/-- A finite subnormal series from the trivial subgroup to `K`, with cyclic factors. -/
inductive HasCyclicSeries : Subgroup G → Prop
  | bot : HasCyclicSeries ⊥
  | step {H K : Subgroup G} (hle : H ≤ K)
      (hnormal : (H.subgroupOf K).Normal)
      (hcyclic : letI := hnormal; IsCyclic (K ⧸ H.subgroupOf K))
      (previous : HasCyclicSeries H) : HasCyclicSeries K

/-- Polycyclicity means a finite subnormal series with cyclic factors. -/
def IsPolycyclic (G : Type*) [Group G] : Prop := HasCyclicSeries (⊤ : Subgroup G)

/-- Adding a single generator to a subgroup gives a cyclic quotient when that
subgroup is normal in the enlarged subgroup. -/
theorem closure_insert_factor_cyclic (s : Set G) (a : G)
    [(Subgroup.closure s).Normal] :
    IsCyclic ((Subgroup.closure (insert a s)) ⧸
      (Subgroup.closure s).subgroupOf (Subgroup.closure (insert a s))) := by
  classical
  let K := Subgroup.closure (insert a s)
  let N := (Subgroup.closure s).subgroupOf K
  let qa : K ⧸ N := QuotientGroup.mk' N ⟨a, Subgroup.subset_closure (Set.mem_insert a s)⟩
  let P := (Subgroup.zpowers qa).comap (QuotientGroup.mk' N)
  have hK : K ≤ P.map K.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    have hxK : x ∈ K := Subgroup.subset_closure hx
    apply Subgroup.mem_map.mpr
    refine ⟨⟨x, hxK⟩, ?_, rfl⟩
    change QuotientGroup.mk' N ⟨x, hxK⟩ ∈ Subgroup.zpowers qa
    rcases hx with rfl | hx
    · exact Subgroup.mem_zpowers qa
    · have hxN : (⟨x, hxK⟩ : K) ∈ N := Subgroup.subset_closure hx
      have he : QuotientGroup.mk' N ⟨x, hxK⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hxN
      rw [he]
      exact Subgroup.one_mem _
  have hP : P = ⊤ := by
    apply Subgroup.map_subtype_inj.mp
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact le_antisymm (Subgroup.map_subtype_le P) hK
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨qa, top_unique ?_⟩
  intro q _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
  change x ∈ P
  rw [hP]
  trivial

/-- A finite set of generators in an abelian group has a cyclic subnormal series. -/
theorem closure_finset_hasCyclicSeries {A : Type*} [CommGroup A] (s : Finset A) :
    HasCyclicSeries (Subgroup.closure (s : Set A)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasCyclicSeries.bot (G := A))
  | @insert a s ha ih =>
      rw [Finset.coe_insert]
      refine HasCyclicSeries.step (H := Subgroup.closure (s : Set A)) ?_ inferInstance ?_ ih
      · exact Subgroup.closure_mono (by simp)
      · exact closure_insert_factor_cyclic (s : Set A) a

/-- Every finitely generated abelian group is polycyclic, via the constructed series. -/
theorem isPolycyclic_of_commGroup_fg (A : Type*) [CommGroup A] [Group.FG A] :
    IsPolycyclic A := by
  obtain ⟨s, hs⟩ := Group.FG.out (G := A)
  unfold IsPolycyclic
  rw [← hs]
  exact closure_finset_hasCyclicSeries s

/-- The abelian criterion also applies when commutativity is supplied as a theorem. -/
theorem isPolycyclic_of_fg_of_comm (A : Type*) [hA : Group A] [Group.FG A]
    (hcomm : ∀ a b : A, a * b = b * a) : IsPolycyclic A := by
  let : CommGroup A := { hA with mul_comm := hcomm }
  exact isPolycyclic_of_commGroup_fg A

/-- A group with a finite cyclic subnormal series is solvable. -/
theorem HasCyclicSeries.solvable {K : Subgroup G} (h : HasCyclicSeries K) :
    Group.IsSolvable K := by
  induction h with
  | bot => infer_instance
  | @step H K hle hnormal hcyclic previous ih =>
      have := hnormal
      have := hcyclic
      have := ih
      let : CommGroup (K ⧸ H.subgroupOf K) := IsCyclic.commGroup
      exact Group.isSolvable_of_ker_le_range (Subgroup.inclusion hle)
        (QuotientGroup.mk' (H.subgroupOf K)) (by simp)

/-- The cyclic-series definition implies mathlib's solvability predicate. -/
theorem IsPolycyclic.solvable {A : Type*} [Group A] (h : IsPolycyclic A) :
    Group.IsSolvable A := by
  have : Group.IsSolvable (⊤ : Subgroup A) := HasCyclicSeries.solvable h
  exact Group.isSolvable_of_surjective (f := Subgroup.topEquiv.toMonoidHom)
    Subgroup.topEquiv.surjective

end Vtlean.Finitary
