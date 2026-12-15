import Vtlean.Finitary.NilpotentInvariantEigenspace
import Vtlean.Finitary.VirtualNilpotentTransport
import Vtlean.Finitary.ScalarIntegralConjugation

/-! # Proper invariant subspaces pulled back from the actual VN matrix image -/

namespace Vtlean.Finitary

open Matrix
open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- A VN actual matrix image gives a proper invariant scalar
subspace on a constructed normal finite-index subgroup of the original
acting group. All image-subgroup and preimage steps are actual. -/
theorem vn_image_exists_finiteIndex_proper_invariant_subspace
    {n : ℕ} (hn : 1 < n) (ρ : G →* GeneralLinearGroup (Fin n) ℂ)
    (hVN : Group.IsVirtuallyNilpotent ρ.range) :
    ∃ (K : Subgroup G) (W : Submodule ℂ (Fin n → ℂ)), K.Normal ∧ K.FiniteIndex ∧
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ Module.finrank ℂ W < n ∧
      ∀ h ∈ K, ∀ v ∈ W, (ρ h).val *ᵥ v ∈ W := by
  obtain ⟨N, _, hNindex, hNnil⟩ := exists_normal_nilpotent_core hVN
  have := hNindex
  have := hNnil
  let σ := ρ.range.subtype.comp N.subtype
  obtain ⟨L, W, _, hLindex, _, hWbot, hWtop, hdim, hstable⟩ :=
    nilpotent_exists_finiteIndex_proper_invariant_subspace hn σ
  have := hLindex
  let U := L.map N.subtype
  have : U.FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hLindex.index_ne_zero hNindex.index_ne_zero
  let K := U.comap ρ.rangeRestrict
  have : K.FiniteIndex := finiteIndex_comap U ρ.rangeRestrict
  refine ⟨K.normalCore, W, inferInstance, inferInstance, hWbot, hWtop, hdim, ?_⟩
  intro h hh v hv
  have hk : h ∈ K := K.normalCore_le hh
  change ρ.rangeRestrict h ∈ L.map N.subtype at hk
  obtain ⟨l, hl, heq⟩ := hk
  have heq' : σ l = ρ h := congrArg ρ.range.subtype heq
  have hs := hstable l hl v hv
  rw [heq'] at hs
  exact hs

/-- The literal scalar image of integral conjugation is polycyclic whenever
its actual integral matrix image is polycyclic. -/
theorem scalarIntegralConjugation_range_polycyclic {n : ℕ} (A : Subgroup G)
    [A.Normal] [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hpoly : IsPolycyclic (integralConjugation A b).range) :
    IsPolycyclic (scalarIntegralConjugation ℂ A b).range := by
  let f := (GeneralLinearGroup.map (Int.castRingHom ℂ)).comp (integralConjugation A b).range.subtype
  have hp : IsPolycyclic f.range := IsPolycyclic.of_surjective f.rangeRestrict
    f.rangeRestrict_surjective hpoly
  have hr : f.range = (scalarIntegralConjugation ℂ A b).range := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨g, hg⟩ := u.property
      exact ⟨g, by change GeneralLinearGroup.map (Int.castRingHom ℂ) _ = _; rw [hg]; rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(integralConjugation A b).rangeRestrict g, rfl⟩
  exact IsPolycyclic.of_injective (MulEquiv.subgroupCongr hr).symm.toMonoidHom
    (MulEquiv.subgroupCongr hr).symm.injective hp

/-- The same actual scalar matrix image retains the VN predicate. -/
theorem scalarIntegralConjugation_range_vn {n : ℕ} (A : Subgroup G)
    [A.Normal] [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hVN : Group.IsVirtuallyNilpotent (integralConjugation A b).range) :
    Group.IsVirtuallyNilpotent (scalarIntegralConjugation ℂ A b).range := by
  let f := (GeneralLinearGroup.map (Int.castRingHom ℂ)).comp (integralConjugation A b).range.subtype
  have hv : Group.IsVirtuallyNilpotent f.range := isVirtuallyNilpotent_of_surjective
    f.rangeRestrict f.rangeRestrict_surjective hVN
  have hr : f.range = (scalarIntegralConjugation ℂ A b).range := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨g, hg⟩ := u.property
      exact ⟨g, by change GeneralLinearGroup.map (Int.castRingHom ℂ) _ = _; rw [hg]; rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(integralConjugation A b).rangeRestrict g, rfl⟩
  exact (isVirtuallyNilpotent_mulEquiv_iff (MulEquiv.subgroupCongr hr)).mp hv

/-- The actual selected integral action, rather than a replacement
representation, has the constructed finite-index invariant-subspace reduction. -/
theorem integral_vn_image_exists_finiteIndex_proper_invariant_subspace
    {n : ℕ} (hn : 1 < n) (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (hVN : Group.IsVirtuallyNilpotent (integralConjugation A b).range) :
    ∃ (K : Subgroup G) (W : Submodule ℂ (Fin n → ℂ)), K.Normal ∧ K.FiniteIndex ∧
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ Module.finrank ℂ W < n ∧
      ∀ h ∈ K, ∀ v ∈ W, (scalarIntegralConjugation ℂ A b h).val *ᵥ v ∈ W :=
  vn_image_exists_finiteIndex_proper_invariant_subspace hn _ (scalarIntegralConjugation_range_vn A b hVN)

end Vtlean.Finitary
