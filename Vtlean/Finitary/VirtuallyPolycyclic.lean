import Vtlean.Finitary.QuotientFactorTransport
import Mathlib.GroupTheory.Index

/-! # Virtually polycyclic groups via actual finite-index subgroups -/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H]

/-- Virtual polycyclicity means existence of an actual polycyclic subgroup
of finite index. Polycyclicity retains its finite cyclic-series definition. -/
def IsVirtuallyPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ P : Subgroup G, P.FiniteIndex ∧ IsPolycyclic P

/-- Polycyclic groups are virtually polycyclic. -/
theorem IsPolycyclic.virtuallyPolycyclic (h : IsPolycyclic G) :
    IsVirtuallyPolycyclic G :=
  ⟨⊤, inferInstance, IsPolycyclic.of_injective (⊤ : Subgroup G).subtype
    Subtype.val_injective h⟩

/-- Finite groups have the trivial polycyclic subgroup of finite index. -/
theorem isVirtuallyPolycyclic_of_finite [Finite G] : IsVirtuallyPolycyclic G :=
  ⟨⊥, inferInstance, (HasCyclicSeries.bot (G := G)).polycyclic⟩

/-- A finite-index subgroup pulls back to a finite-index subgroup under any
homomorphism; surjectivity is not needed. -/
theorem finiteIndex_comap (P : Subgroup H) [P.FiniteIndex] (f : G →* H) :
    (P.comap f).FiniteIndex := by
  constructor
  rw [P.index_comap f]
  have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := P) (K := f.range)
  exact Subgroup.relIndex_ne_zero

/-- Virtual polycyclicity passes to embedded groups, in particular subgroups. -/
theorem IsVirtuallyPolycyclic.of_injective (f : G →* H) (hf : Function.Injective f)
    (h : IsVirtuallyPolycyclic H) : IsVirtuallyPolycyclic G := by
  obtain ⟨P, hP, hpoly⟩ := h
  have := hP
  refine ⟨P.comap f, finiteIndex_comap P f, ?_⟩
  apply IsPolycyclic.of_injective (f.subgroupComap P) _ hpoly
  intro x y hxy
  apply Subtype.ext
  exact hf (congrArg Subtype.val hxy)

/-- Virtual polycyclicity passes to surjective homomorphic images. -/
theorem IsVirtuallyPolycyclic.of_surjective (f : G →* H) (hf : Function.Surjective f)
    (h : IsVirtuallyPolycyclic G) : IsVirtuallyPolycyclic H := by
  obtain ⟨P, hP, hpoly⟩ := h
  refine ⟨P.map f, ⟨ne_zero_of_dvd_ne_zero hP.index_ne_zero (P.index_map_dvd hf)⟩, ?_⟩
  exact IsPolycyclic.of_surjective (f.subgroupMap P) (f.subgroupMap_surjective P) hpoly

/-- A virtually polycyclic subgroup of finite index makes its ambient group
virtually polycyclic; both index bounds refer to actual subgroups. -/
theorem isVirtuallyPolycyclic_of_finiteIndex (K : Subgroup G) [K.FiniteIndex]
    (h : IsVirtuallyPolycyclic K) : IsVirtuallyPolycyclic G := by
  obtain ⟨P, hP, hpoly⟩ := h
  refine ⟨P.map K.subtype, ?_, ?_⟩
  · constructor
    rw [Subgroup.index_map_subtype (K := P)]
    exact mul_ne_zero hP.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  · exact IsPolycyclic.of_surjective (K.subtype.subgroupMap P)
      (K.subtype.subgroupMap_surjective P) hpoly

/-- Virtual polycyclicity is unchanged on passing to a finite-index subgroup. -/
theorem isVirtuallyPolycyclic_finiteIndex_iff (K : Subgroup G) [K.FiniteIndex] :
    IsVirtuallyPolycyclic K ↔ IsVirtuallyPolycyclic G :=
  ⟨isVirtuallyPolycyclic_of_finiteIndex K,
    IsVirtuallyPolycyclic.of_injective K.subtype Subtype.val_injective⟩

/-- Every virtually polycyclic group has a normal polycyclic subgroup of
finite index, obtained by taking the normal core of the given subgroup. -/
theorem IsVirtuallyPolycyclic.exists_normal_core (h : IsVirtuallyPolycyclic G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ IsPolycyclic N := by
  obtain ⟨P, hP, hpoly⟩ := h
  have := hP
  exact ⟨P.normalCore, inferInstance, inferInstance,
    IsPolycyclic.of_injective (Subgroup.inclusion P.normalCore_le)
      (Subgroup.inclusion_injective _) hpoly⟩

/-- In an infinite virtually polycyclic group the normal polycyclic core
cannot be trivial: a finite finite-index subgroup would make the group finite. -/
theorem IsVirtuallyPolycyclic.exists_nontrivial_normal_core [Infinite G]
    (h : IsVirtuallyPolycyclic G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ IsPolycyclic N ∧ N ≠ ⊥ := by
  obtain ⟨N, hN, hfin, hpoly⟩ := h.exists_normal_core
  refine ⟨N, hN, hfin, hpoly, ?_⟩
  intro heq
  subst N
  have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex (⊥ : Subgroup G)).mpr
    ⟨inferInstance, hfin⟩
  exact not_finite G

/-- Extensions with polycyclic kernel and virtually polycyclic quotient are
virtually polycyclic, by lifting the quotient's finite-index cyclic series. -/
theorem isVirtuallyPolycyclic_extension_of_polycyclic_kernel (N : Subgroup G) [N.Normal]
    (hN : IsPolycyclic N) (hQ : IsVirtuallyPolycyclic (G ⧸ N)) :
    IsVirtuallyPolycyclic G := by
  obtain ⟨P, hP, hpoly⟩ := hQ
  have := hP
  have hker : HasCyclicSeries (QuotientGroup.mk' N).ker := by
    simpa using hN.hasCyclicSeries
  exact ⟨P.comap (QuotientGroup.mk' N), finiteIndex_comap P _,
    (hpoly.hasCyclicSeries.comap (QuotientGroup.mk' N) hker).polycyclic⟩

/-- An extension with finite quotient preserves virtual polycyclicity. -/
theorem isVirtuallyPolycyclic_extension_of_finite_quotient (N : Subgroup G) [N.Normal]
    [Finite (G ⧸ N)] (hN : IsVirtuallyPolycyclic N) : IsVirtuallyPolycyclic G := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := N)
  exact isVirtuallyPolycyclic_of_finiteIndex N hN

end Vtlean.Finitary
