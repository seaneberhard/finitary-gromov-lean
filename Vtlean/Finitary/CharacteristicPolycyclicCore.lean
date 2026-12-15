import Vtlean.Finitary.PolycyclicFiniteGeneration

/-! # A characteristic polycyclic subgroup of finite index -/

namespace Vtlean.Finitary

variable {G H : Type*} [Group G] [Group H]

/-- A homomorphism out of a finitely generated group is determined by its
values on a finite generating set. Thus finite targets give finitely many maps. -/
theorem finite_hom_of_fg [Group.FG G] [Finite H] : Finite (G →* H) := by
  classical
  obtain ⟨S, hS⟩ := Group.FG.out (G := G)
  let restrict : (G →* H) → (S → H) := fun f s => f s
  apply Finite.of_injective restrict
  intro f g hfg
  apply MonoidHom.eq_of_eqOn_dense hS
  intro x hx
  exact congrFun hfg ⟨x, hx⟩

/-- The intersection of kernels of all maps to one fixed target group. -/
def commonHomKernel (G H : Type*) [Group G] [Group H] : Subgroup G :=
  ⨅ f : G →* H, f.ker

/-- Precomposition by an automorphism preserves the common kernel. -/
theorem commonHomKernel_characteristic : (commonHomKernel G H).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  change e x ∈ commonHomKernel G H
  simp only [commonHomKernel, Subgroup.mem_iInf, MonoidHom.mem_ker] at hx ⊢
  intro f
  exact hx (f.comp e.toMonoidHom)

/-- For a finitely generated source and finite target, the common kernel is
a finite intersection of finite-index subgroups. -/
theorem commonHomKernel_finiteIndex [Group.FG G] [Finite H] :
    (commonHomKernel G H).FiniteIndex := by
  have : Finite (G →* H) := finite_hom_of_fg
  exact Subgroup.finiteIndex_iInf fun f => inferInstance

/-- The common kernel lies inside the kernel of each individual map. -/
theorem commonHomKernel_le_ker (f : G →* H) : commonHomKernel G H ≤ f.ker :=
  iInf_le _ f

/-- Every virtually polycyclic group has a characteristic polycyclic subgroup
of finite index. Use all maps to the finite quotient by a normal polycyclic core. -/
theorem IsVirtuallyPolycyclic.exists_characteristic_core (h : IsVirtuallyPolycyclic G) :
    ∃ K : Subgroup G, K.Characteristic ∧ K.FiniteIndex ∧ IsPolycyclic K := by
  have := h.fg
  obtain ⟨P, hnormal, hindex, hpoly⟩ := h.exists_normal_core
  have := hnormal
  have := hindex
  let K := commonHomKernel G (G ⧸ P)
  have hle : K ≤ P := by
    simpa only [QuotientGroup.ker_mk'] using commonHomKernel_le_ker (QuotientGroup.mk' P)
  exact ⟨K, commonHomKernel_characteristic, commonHomKernel_finiteIndex,
    IsPolycyclic.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle) hpoly⟩

end Vtlean.Finitary
