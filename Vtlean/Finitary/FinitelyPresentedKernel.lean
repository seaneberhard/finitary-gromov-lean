import Mathlib.GroupTheory.FinitelyPresentedGroup

/-! # Finite normal generation of kernels with finitely presented quotient

A finite presentation of the target can be lifted across any surjection from
a finitely generated group. Besides the lifted relators, only one correction
for each generator of the domain is required.
-/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H]

/-- A surjection from a finitely generated group onto a finitely presented
group has finitely normally generated kernel. The domain need not itself be
finitely presented. -/
theorem finitelyNormallyGenerated_ker_of_finitelyPresented [Group.FG G]
    [Group.IsFinitelyPresented H] (f : G →* H) (hf : Function.Surjective f) :
    f.ker.IsFinitelyNormallyGenerated := by
  classical
  obtain ⟨n, q, hq, R, hR, hrel⟩ := Group.IsFinitelyPresented.out (G := H)
  obtain ⟨S, hS, hSfinite⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let a : FreeGroup (Fin n) →* G :=
    FreeGroup.lift (fun i => Function.surjInv hf (q (FreeGroup.of i)))
  have ha : f.comp a = q := by
    apply FreeGroup.ext_hom
    intro i
    simp [a, Function.surjInv_eq]
  have ha_apply (w : FreeGroup (Fin n)) : f (a w) = q w :=
    DFunLike.congr_fun ha w
  let t : G → FreeGroup (Fin n) := fun g => Function.surjInv hq (f g)
  have ht (g : G) : q (t g) = f g := Function.surjInv_eq hq (f g)
  let correction : G → G := fun g => g / a (t g)
  let T : Set G := a '' R ∪ correction '' S
  let N : Subgroup G := Subgroup.normalClosure T
  have hNle : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro g (hg | hg)
    · obtain ⟨w, hw, rfl⟩ := hg
      change f (a w) = 1
      rw [ha_apply]
      exact (show w ∈ q.ker from hrel ▸ Subgroup.subset_normalClosure hw)
    · obtain ⟨g, _, rfl⟩ := hg
      change f (g / a (t g)) = 1
      simp only [map_div, ha_apply, ht, div_self']
  let p : G →* G ⧸ N := QuotientGroup.mk' N
  have hkill : q.ker ≤ (p.comp a).ker := by
    rw [← hrel]
    apply Subgroup.normalClosure_le_normal
    intro w hw
    change p (a w) = 1
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure (Or.inl ⟨w, hw, rfl⟩))
  let b : H →* G ⧸ N := q.liftOfSurjective hq ⟨p.comp a, hkill⟩
  have hb (w : FreeGroup (Fin n)) : b (q w) = p (a w) := by
    exact q.liftOfRightInverse_comp_apply (Function.surjInv hq)
      (Function.rightInverse_surjInv hq) ⟨p.comp a, hkill⟩ w
  have hfactor : b.comp f = p := by
    apply MonoidHom.eq_of_eqOn_dense hS
    intro g hg
    change b (f g) = p g
    rw [← ht g, hb]
    apply Eq.symm
    exact QuotientGroup.eq_iff_div_mem.mpr
      (Subgroup.subset_normalClosure (Or.inr ⟨g, hg, rfl⟩))
  have hker : f.ker = N := by
    apply le_antisymm _ hNle
    intro g hg
    apply (QuotientGroup.eq_one_iff g).mp
    change p g = 1
    rw [← hfactor, MonoidHom.comp_apply, show f g = 1 from hg, map_one]
  exact ⟨T, (hR.image a).union (hSfinite.image correction), hker.symm⟩

/-- Every normal subgroup of a finitely generated group with finitely
presented quotient is finitely normally generated in the ambient group. -/
theorem finitelyNormallyGenerated_of_finitelyPresented_quotient [Group.FG G]
    (N : Subgroup G) [N.Normal] [Group.IsFinitelyPresented (G ⧸ N)] :
    N.IsFinitelyNormallyGenerated := by
  simpa only [QuotientGroup.ker_mk'] using
    finitelyNormallyGenerated_ker_of_finitelyPresented (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N)

/-- A finite set of normal generators lying in a directed union of normal
subgroups already lies in one member of that family. -/
theorem finitelyNormallyGenerated_le_directed_iSup {ι : Type*} [Nonempty ι]
    (K : ι → Subgroup G) [∀ i, (K i).Normal] (hK : Directed (· ≤ ·) K)
    {N : Subgroup G} (hN : N.IsFinitelyNormallyGenerated) (hle : N ≤ iSup K) :
    ∃ i, N ≤ K i := by
  classical
  obtain ⟨S, hSfinite, rfl⟩ := hN
  have hdir : Directed (· ⊆ ·) (fun i => (K i : Set G)) := hK
  have hS : (hSfinite.toFinset : Set G) ⊆ ⋃ i, (K i : Set G) := by
    rw [hSfinite.coe_toFinset, ← Subgroup.coe_iSup_of_directed hK]
    exact fun _ hx => hle (Subgroup.subset_normalClosure hx)
  obtain ⟨i, hi⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion hS
  refine ⟨i, Subgroup.normalClosure_le_normal ?_⟩
  simpa only [hSfinite.coe_toFinset] using hi

/-- A directed family of normal subgroups of a finitely generated group
attains its supremum if the quotient by that supremum is finitely presented.
This is the compactness input for the maximal-quotient argument. -/
theorem directed_normal_family_stabilizes_of_finitelyPresented [Group.FG G]
    {ι : Type*} [Nonempty ι] (K : ι → Subgroup G) [∀ i, (K i).Normal]
    (hK : Directed (· ≤ ·) K) [Group.IsFinitelyPresented (G ⧸ iSup K)] :
    ∃ i, K i = iSup K := by
  have hfg := finitelyNormallyGenerated_of_finitelyPresented_quotient (iSup K)
  obtain ⟨i, hi⟩ := finitelyNormallyGenerated_le_directed_iSup K hK hfg le_rfl
  exact ⟨i, le_antisymm (le_iSup K i) hi⟩

end Vtlean.Finitary
