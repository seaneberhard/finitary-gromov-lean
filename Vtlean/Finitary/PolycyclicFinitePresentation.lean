import Vtlean.Finitary.FinitelyPresentedExtension

/-! # Finite presentation of virtually polycyclic groups

Finite presentation follows along the actual cyclic series by extension
closure, and then passes through the finite quotient of the normal core.
-/

namespace Vtlean.Finitary

variable {G : Type*} [Group G]

/-- Every cyclic group is a finitely presented quotient of the integers. -/
theorem finitelyPresented_of_isCyclic [IsCyclic G] : Group.IsFinitelyPresented G := by
  obtain ⟨g, hg⟩ := exists_zpow_surjective G
  let f : Multiplicative ℤ →* G := zpowersHom G g
  have : Group.FG f.ker := group_fg_of_isCyclic
  apply Group.IsFinitelyPresented.of_surjective f _
    (Subgroup.IsFinitelyNormallyGenerated.of_FG f.ker)
  intro x
  obtain ⟨n, rfl⟩ := hg x
  exact ⟨Multiplicative.ofAdd n, rfl⟩

/-- Finite presentation follows by induction through the cyclic factors. -/
theorem HasCyclicSeries.finitelyPresented {K : Subgroup G} (h : HasCyclicSeries K) :
    Group.IsFinitelyPresented K := by
  induction h with
  | bot => infer_instance
  | @step A B hle hnormal hcyclic previous ih =>
    have := hnormal
    have := hcyclic
    have := ih
    have : Group.IsFinitelyPresented (B ⧸ A.subgroupOf B) := finitelyPresented_of_isCyclic
    have : Group.IsFinitelyPresented (A.subgroupOf B) :=
      Group.IsFinitelyPresented.equiv (Subgroup.subgroupOfEquivOfLe hle).symm
    exact finitelyPresented_extension (A.subgroupOf B)

/-- Polycyclicity supplies an actual finite presentation. -/
theorem IsPolycyclic.finitelyPresented (h : IsPolycyclic G) : Group.IsFinitelyPresented G := by
  have := HasCyclicSeries.finitelyPresented h
  exact Group.IsFinitelyPresented.equiv Subgroup.topEquiv

/-- A normal polycyclic finite-index core and its finite quotient give finite
presentation of every virtually polycyclic group. -/
theorem IsVirtuallyPolycyclic.finitelyPresented (h : IsVirtuallyPolycyclic G) :
    Group.IsFinitelyPresented G := by
  obtain ⟨N, hnormal, hindex, hpoly⟩ := h.exists_normal_core
  have := hnormal
  have := hindex
  have := hpoly.finitelyPresented
  exact finitelyPresented_extension N

end Vtlean.Finitary
