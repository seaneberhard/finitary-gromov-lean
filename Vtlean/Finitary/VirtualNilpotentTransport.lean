import Vtlean.Finitary.PolycyclicFiniteGeneration
import Mathlib.GroupTheory.Nilpotent

/-! # Actual virtual nilpotence under subgroups, quotients and finite index -/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H]

/-- Nilpotence pulls back along an injective group homomorphism. -/
theorem nilpotent_of_injective (f : G →* H) (hf : Function.Injective f)
    [Group.IsNilpotent H] : Group.IsNilpotent G := by
  apply Subgroup.isNilpotent_of_ker_le_center f
  rw [(MonoidHom.ker_eq_bot_iff f).mpr hf]
  exact bot_le

/-- A finite group is virtually nilpotent via its actual trivial subgroup. -/
theorem isVirtuallyNilpotent_of_finite [Finite G] : Group.IsVirtuallyNilpotent G :=
  ⟨⊥, inferInstance, inferInstance⟩

/-- Virtual nilpotence passes to embedded groups, using a genuine finite-index comap. -/
theorem isVirtuallyNilpotent_of_injective (f : G →* H) (hf : Function.Injective f)
    (h : Group.IsVirtuallyNilpotent H) : Group.IsVirtuallyNilpotent G := by
  obtain ⟨N, hnil, hindex⟩ := h
  have := hnil
  have := hindex
  refine ⟨N.comap f, ?_, finiteIndex_comap N f⟩
  apply nilpotent_of_injective (f.subgroupComap N)
  intro x y heq
  exact Subtype.ext (hf (congrArg Subtype.val heq))

/-- Virtual nilpotence passes to surjective group images. -/
theorem isVirtuallyNilpotent_of_surjective (f : G →* H) (hf : Function.Surjective f)
    (h : Group.IsVirtuallyNilpotent G) : Group.IsVirtuallyNilpotent H := by
  obtain ⟨N, hnil, hindex⟩ := h
  have := hnil
  refine ⟨N.map f, Group.nilpotent_of_surjective (f.subgroupMap N)
    (f.subgroupMap_surjective N), ?_⟩
  exact ⟨ne_zero_of_dvd_ne_zero hindex.index_ne_zero (N.index_map_dvd hf)⟩

/-- A virtually nilpotent finite-index subgroup makes the whole group virtually nilpotent. -/
theorem isVirtuallyNilpotent_of_finiteIndex (K : Subgroup G) [K.FiniteIndex]
    (h : Group.IsVirtuallyNilpotent K) : Group.IsVirtuallyNilpotent G := by
  obtain ⟨N, hnil, hindex⟩ := h
  have := hnil
  refine ⟨N.map K.subtype, Group.nilpotent_of_surjective (K.subtype.subgroupMap N)
    (K.subtype.subgroupMap_surjective N), ?_⟩
  constructor
  rw [Subgroup.index_map_subtype (K := N)]
  exact mul_ne_zero hindex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero

/-- Virtual nilpotence is invariant under passage to an actual finite-index subgroup. -/
theorem isVirtuallyNilpotent_finiteIndex_iff (K : Subgroup G) [K.FiniteIndex] :
    Group.IsVirtuallyNilpotent K ↔ Group.IsVirtuallyNilpotent G :=
  ⟨isVirtuallyNilpotent_of_finiteIndex K,
    isVirtuallyNilpotent_of_injective K.subtype Subtype.val_injective⟩

/-- Virtual nilpotence respects actual group isomorphisms. -/
theorem isVirtuallyNilpotent_mulEquiv_iff (e : G ≃* H) :
    Group.IsVirtuallyNilpotent G ↔ Group.IsVirtuallyNilpotent H :=
  ⟨isVirtuallyNilpotent_of_surjective e.toMonoidHom e.surjective,
    isVirtuallyNilpotent_of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- A virtually nilpotent group has an actual normal nilpotent finite-index core. -/
theorem exists_normal_nilpotent_core (h : Group.IsVirtuallyNilpotent G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsNilpotent N := by
  obtain ⟨K, hnil, hindex⟩ := h
  have := hnil
  have := hindex
  exact ⟨K.normalCore, inferInstance, inferInstance,
    nilpotent_of_injective (Subgroup.inclusion K.normalCore_le)
      (Subgroup.inclusion_injective _)⟩

/-- Failure of virtual nilpotence forces infinitude without a finite-generation premise. -/
theorem infinite_of_nonVirtuallyNilpotent (h : ¬ Group.IsVirtuallyNilpotent G) :
    Infinite G := by
  cases finite_or_infinite G with
  | inl hfin => have := hfin; exact False.elim (h isVirtuallyNilpotent_of_finite)
  | inr hinf => exact hinf

/-- Central kernels preserve virtual nilpotence on pullback: the preimage of
the selected nilpotent finite-index subgroup is an actual central extension. -/
theorem isVirtuallyNilpotent_of_central_kernel (f : G →* H)
    (hcentral : f.ker ≤ Subgroup.center G) (h : Group.IsVirtuallyNilpotent H) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨N, hnil, hindex⟩ := h
  have := hnil
  have := hindex
  refine ⟨N.comap f, ?_, finiteIndex_comap N f⟩
  apply Subgroup.isNilpotent_of_ker_le_center (f.subgroupComap N)
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  have hx' : x.val ∈ f.ker := by
    exact congrArg Subtype.val hx
  exact Subgroup.mem_center_iff.mp (hcentral hx') y.val

/-- The remaining virtually-polycyclic/non-VN input reduces to an actual
normal finite-index polycyclic core which is itself not virtually nilpotent. -/
theorem IsVirtuallyPolycyclic.exists_nonVN_normal_core
    (hpoly : IsVirtuallyPolycyclic G) (hnon : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ IsPolycyclic N ∧
      ¬ Group.IsVirtuallyNilpotent N := by
  obtain ⟨N, hnormal, hindex, hN⟩ := hpoly.exists_normal_core
  have := hindex
  exact ⟨N, hnormal, hindex, hN,
    fun h => hnon (isVirtuallyNilpotent_of_finiteIndex N h)⟩

/-- The same core has genuine finite generation, solvability and infinitude. -/
theorem IsVirtuallyPolycyclic.exists_infinite_fg_solvable_nonVN_core
    (hpoly : IsVirtuallyPolycyclic G) (hnon : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ IsPolycyclic N ∧
      Group.FG N ∧ Group.IsSolvable N ∧ Infinite N ∧
      ¬ Group.IsVirtuallyNilpotent N := by
  obtain ⟨N, hnormal, hindex, hN, hnonN⟩ := hpoly.exists_nonVN_normal_core hnon
  exact ⟨N, hnormal, hindex, hN, hN.fg, hN.solvable,
    infinite_of_nonVirtuallyNilpotent hnonN, hnonN⟩

end Vtlean.Finitary
