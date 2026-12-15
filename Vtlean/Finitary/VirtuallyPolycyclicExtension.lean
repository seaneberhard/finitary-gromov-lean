import Vtlean.Finitary.CharacteristicPolycyclicCore
import Vtlean.Finitary.FiniteKernelExtension

/-! # Full extension closure of virtually polycyclic groups -/

namespace Vtlean.Finitary

variable {G : Type*} [Group G]

/-- A subgroup with finite index over its intersection with a normal subgroup
has finite image in the ambient quotient. -/
theorem finite_quotient_image_of_finiteIndex (P N : Subgroup G) [P.Normal]
    [(P.subgroupOf N).FiniteIndex] : Finite (N.map (QuotientGroup.mk' P)) := by
  let f := (QuotientGroup.mk' P).subgroupMap N
  have hker : P.subgroupOf N ≤ f.ker := by
    intro x hx
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff x.val).mpr hx
  exact Finite.of_surjective (QuotientGroup.lift (P.subgroupOf N) f hker)
    (QuotientGroup.lift_surjective_of_surjective _ f
      ((QuotientGroup.mk' P).subgroupMap_surjective N) hker)

/-- Virtual polycyclicity is closed under extensions. A characteristic
polycyclic finite-index subgroup of the kernel is normal in the ambient group;
factoring it out leaves a finite-kernel extension. -/
theorem isVirtuallyPolycyclic_extension (N : Subgroup G) [N.Normal]
    (hN : IsVirtuallyPolycyclic N) (hQ : IsVirtuallyPolycyclic (G ⧸ N)) :
    IsVirtuallyPolycyclic G := by
  obtain ⟨K, hchar, hindex, hpoly⟩ := hN.exists_characteristic_core
  have := hchar
  let P := K.map N.subtype
  have : P.Normal := inferInstance
  have hPN : P ≤ N := (K.map_le_range N.subtype).trans_eq N.range_subtype
  have heq : P.subgroupOf N = K := by
    change (K.map N.subtype).comap N.subtype = K
    rw [Subgroup.comap_map_eq, N.subtype.ker_eq_bot Subtype.val_injective, sup_bot_eq]
  have : (P.subgroupOf N).FiniteIndex := heq.symm ▸ hindex
  have hPpoly : IsPolycyclic P := IsPolycyclic.of_surjective
    (N.subtype.subgroupMap K) (N.subtype.subgroupMap_surjective K) hpoly
  have hmap : P ≤ N.comap (MonoidHom.id G) := by simpa only [Subgroup.comap_id] using hPN
  let f : (G ⧸ P) →* (G ⧸ N) := QuotientGroup.map P N (MonoidHom.id G) hmap
  have : Finite f.ker := by
    dsimp only [f]
    rw [QuotientGroup.ker_map, Subgroup.comap_id]
    exact finite_quotient_image_of_finiteIndex P N
  exact isVirtuallyPolycyclic_extension_of_polycyclic_kernel P hPpoly
    (isVirtuallyPolycyclic_of_finite_ker f hQ)

end Vtlean.Finitary
