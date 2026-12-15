import Mathlib.GroupTheory.Finiteness

/-! # Finite generation under homomorphisms -/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H]

/-- Finite generation of an injective image gives finite generation of the subgroup itself. -/
theorem subgroup_fg_of_injective_image (K : Subgroup G) (f : G →* H)
    (hf : Function.Injective f) (hfg : (K.map f).FG) : K.FG := by
  have : Group.FG (K.map f) := (Group.fg_iff_subgroup_fg _).mpr hfg
  have he := K.equivMapOfInjective f hf
  have hK : Group.FG K := Group.fg_of_surjective (f := he.symm.toMonoidHom) he.symm.surjective
  exact (Group.fg_iff_subgroup_fg _).mp hK

/-- Finite generation is preserved by the actual image subgroup. -/
theorem subgroup_fg_image (K : Subgroup G) (f : G →* H) (hfg : K.FG) : (K.map f).FG := by
  classical
  obtain ⟨s, hs⟩ := hfg
  refine ⟨s.image f, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hs]

end Vtlean.Finitary
