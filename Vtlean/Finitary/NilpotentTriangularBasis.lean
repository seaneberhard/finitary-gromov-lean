import Vtlean.Finitary.AdaptedInvariantBasis
import Vtlean.Finitary.NilpotentLinearInvariantReduction

/-! # Actual finite-index triangular bases for nilpotent complex actions -/

namespace Vtlean.Finitary

open Matrix

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Reindexing by equality of the displayed dimensions preserves triangularity. -/
theorem upperTriangular_toMatrix_reindex_finCongr {n m : ℕ} (h : n = m)
    (b : Module.Basis (Fin n) ℂ V) (f : V →ₗ[ℂ] V)
    (hb : (LinearMap.toMatrix b b f).IsUpperTriangular) :
    (LinearMap.toMatrix (b.reindex (finCongr h)) (b.reindex (finCongr h)) f).IsUpperTriangular := by
  subst m
  simpa using hb

variable [FiniteDimensional ℂ V]

/-- Dimension induction constructs one actual common upper triangular basis
on a normal finite-index subgroup, for every actual nilpotent complex action. -/
theorem nilpotent_linearAction_exists_triangular_basis [Group.IsNilpotent G]
    (ρ : G →* (V ≃ₗ[ℂ] V)) :
    ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧
      ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ g ∈ K, (LinearMap.toMatrix b b (ρ g).toLinearMap).IsUpperTriangular := by
  classical
  generalize hn : Module.finrank ℂ V = n
  induction n using Nat.strong_induction_on generalizing G V with
  | h n ih =>
    by_cases hsmall : n ≤ 1
    · refine ⟨⊤, inferInstance, inferInstance, Module.finBasisOfFinrankEq ℂ V hn, ?_⟩
      intro g _ i j hij
      have hi := i.isLt
      have hj := j.isLt
      change j.val < i.val at hij
      omega
    · have hlarge : 1 < Module.finrank ℂ V := by omega
      obtain ⟨K, W, _, hKindex, _, hWbot, hWtop, _, hstable⟩ :=
        nilpotent_linearAction_exists_proper_invariant_subspace ρ hlarge
      have := hKindex
      have : Group.IsNilpotent K := nilpotent_of_injective K.subtype Subtype.val_injective
      let ρK := ρ.comp K.subtype
      have hW : ∀ k : K, ∀ v ∈ W, ρK k v ∈ W := fun k v hv => hstable k k.property v hv
      obtain ⟨_, _, hrank, qrank, hsum⟩ := properSubspace_finrank_split W hWbot hWtop
      obtain ⟨Lr, _, hLrindex, br, hr⟩ := ih (Module.finrank ℂ W) (by omega)
        (invariantRestrictionAction ρK W hW) rfl
      obtain ⟨Lq, _, hLqindex, bq, hq⟩ := ih (Module.finrank ℂ (V ⧸ W)) (by omega)
        (invariantQuotientAction ρK W hW) rfl
      have := hLrindex
      have := hLqindex
      let L := Lr ⊓ Lq
      have : L.FiniteIndex := inferInstance
      let J := L.map K.subtype
      have : J.FiniteIndex := by
        constructor
        rw [Subgroup.index_map_subtype]
        exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero hKindex.index_ne_zero
      obtain ⟨Q, hQ⟩ := W.exists_isCompl
      let b := adaptedInvariantBasis W Q hQ br bq
      refine ⟨J.normalCore, inferInstance, inferInstance,
        b.reindex (finCongr (hsum.trans hn)), ?_⟩
      intro g hg
      obtain ⟨k, hk, heq⟩ := J.normalCore_le hg
      have hkr : k ∈ Lr := hk.1
      have hkq : k ∈ Lq := hk.2
      have htri := adaptedInvariantBasis_upperTriangular ρK W Q hQ hW br bq k
        (hr k hkr) (hq k hkq)
      apply upperTriangular_toMatrix_reindex_finCongr
      change (LinearMap.toMatrix b b (ρK k).toLinearMap).IsUpperTriangular at htri
      simpa only [ρK, MonoidHom.comp_apply, heq] using htri

end Vtlean.Finitary
