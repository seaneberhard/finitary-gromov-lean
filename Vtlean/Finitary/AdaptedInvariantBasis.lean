import Vtlean.Finitary.InvariantActionCoordinates
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Actual adapted bases and triangular assembly from restriction and quotient -/

namespace Vtlean.Finitary

open Matrix

variable {G F V : Type*} [Group G] [Field F]
  [AddCommGroup V] [Module F V]

/-- A complement gives an actual splitting of the original subspace and quotient.
The chosen complement is a linear complement; its invariance is not required. -/
noncomputable def subspaceQuotientEquiv (W Q : Submodule F V) (h : IsCompl W Q) :
    (W × (V ⧸ W)) ≃ₗ[F] V :=
  ((LinearEquiv.refl F W).prodCongr (W.quotientEquivOfIsCompl Q h)).trans
    (W.prodEquivOfIsCompl Q h)

theorem subspaceQuotientEquiv_inl (W Q : Submodule F V) (h : IsCompl W Q) (w : W) :
    subspaceQuotientEquiv W Q h (w, 0) = (w : V) := by
  simp [subspaceQuotientEquiv, Submodule.coe_prodEquivOfIsCompl']

theorem subspaceQuotientEquiv_mkQ (W Q : Submodule F V) (h : IsCompl W Q)
    (x : W × (V ⧸ W)) : W.mkQ (subspaceQuotientEquiv W Q h x) = x.2 := by
  simp [subspaceQuotientEquiv, Submodule.coe_prodEquivOfIsCompl',
    Submodule.mk_quotientEquivOfIsCompl_apply]

theorem subspaceQuotientEquiv_symm_snd (W Q : Submodule F V) (h : IsCompl W Q) (v : V) :
    ((subspaceQuotientEquiv W Q h).symm v).2 = W.mkQ v := by
  rw [← subspaceQuotientEquiv_mkQ W Q h ((subspaceQuotientEquiv W Q h).symm v)]
  rw [LinearEquiv.apply_symm_apply]

theorem subspaceQuotientEquiv_symm_coe (W Q : Submodule F V) (h : IsCompl W Q) (w : W) :
    (subspaceQuotientEquiv W Q h).symm (w : V) = (w, 0) :=
  (subspaceQuotientEquiv W Q h).symm_apply_eq.mpr (subspaceQuotientEquiv_inl W Q h w).symm

/-- Join arbitrary actual bases of the invariant space and its actual quotient. -/
noncomputable def adaptedInvariantSumBasis {r q : ℕ} (W Q : Submodule F V)
    (h : IsCompl W Q) (bW : Module.Basis (Fin r) F W)
    (bQ : Module.Basis (Fin q) F (V ⧸ W)) : Module.Basis (Fin r ⊕ Fin q) F V :=
  (bW.prod bQ).map (subspaceQuotientEquiv W Q h)

theorem adaptedInvariantSumBasis_inl {r q : ℕ} (W Q : Submodule F V)
    (h : IsCompl W Q) (bW : Module.Basis (Fin r) F W)
    (bQ : Module.Basis (Fin q) F (V ⧸ W)) (i : Fin r) :
    adaptedInvariantSumBasis W Q h bW bQ (Sum.inl i) = (bW i : V) := by
  simp [adaptedInvariantSumBasis, subspaceQuotientEquiv_inl]

theorem adaptedInvariantSumBasis_mkQ_inr {r q : ℕ} (W Q : Submodule F V)
    (h : IsCompl W Q) (bW : Module.Basis (Fin r) F W)
    (bQ : Module.Basis (Fin q) F (V ⧸ W)) (i : Fin q) :
    W.mkQ (adaptedInvariantSumBasis W Q h bW bQ (Sum.inr i)) = bQ i := by
  simp only [adaptedInvariantSumBasis, Module.Basis.map_apply, Module.Basis.prod_apply,
    Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
  exact subspaceQuotientEquiv_mkQ W Q h (0, bQ i)

theorem adaptedInvariantSumBasis_repr_inl_coe {r q : ℕ} (W Q : Submodule F V)
    (h : IsCompl W Q) (bW : Module.Basis (Fin r) F W)
    (bQ : Module.Basis (Fin q) F (V ⧸ W)) (w : W) (i : Fin r) :
    (adaptedInvariantSumBasis W Q h bW bQ).repr (w : V) (Sum.inl i) = bW.repr w i := by
  simp [adaptedInvariantSumBasis, subspaceQuotientEquiv_symm_coe]

theorem adaptedInvariantSumBasis_repr_inr {r q : ℕ} (W Q : Submodule F V)
    (h : IsCompl W Q) (bW : Module.Basis (Fin r) F W)
    (bQ : Module.Basis (Fin q) F (V ⧸ W)) (v : V) (i : Fin q) :
    (adaptedInvariantSumBasis W Q h bW bQ).repr v (Sum.inr i) = bQ.repr (W.mkQ v) i := by
  simp [adaptedInvariantSumBasis, subspaceQuotientEquiv_symm_snd]

/-- The upper-left block is exactly the restricted action in the chosen basis. -/
theorem adaptedInvariantSumBasis_toMatrix_inl_inl {r q : ℕ}
    (ρ : G →* (V ≃ₗ[F] V)) (W Q : Submodule F V) (h : IsCompl W Q)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W)
    (bW : Module.Basis (Fin r) F W) (bQ : Module.Basis (Fin q) F (V ⧸ W))
    (g : G) (i j : Fin r) :
    LinearMap.toMatrix (adaptedInvariantSumBasis W Q h bW bQ)
        (adaptedInvariantSumBasis W Q h bW bQ) (ρ g).toLinearMap (Sum.inl i) (Sum.inl j) =
      LinearMap.toMatrix bW bW (invariantRestrictionAction ρ W hW g).toLinearMap i j := by
  simp only [LinearMap.toMatrix_apply, adaptedInvariantSumBasis_inl, LinearEquiv.coe_coe]
  rw [← invariantRestrictionAction_apply ρ W hW g (bW j)]
  exact adaptedInvariantSumBasis_repr_inl_coe W Q h bW bQ _ i

/-- The lower-left block is zero by the actual subspace invariance. -/
theorem adaptedInvariantSumBasis_toMatrix_inr_inl {r q : ℕ}
    (ρ : G →* (V ≃ₗ[F] V)) (W Q : Submodule F V) (h : IsCompl W Q)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W)
    (bW : Module.Basis (Fin r) F W) (bQ : Module.Basis (Fin q) F (V ⧸ W))
    (g : G) (i : Fin q) (j : Fin r) :
    LinearMap.toMatrix (adaptedInvariantSumBasis W Q h bW bQ)
        (adaptedInvariantSumBasis W Q h bW bQ) (ρ g).toLinearMap (Sum.inr i) (Sum.inl j) = 0 := by
  simp only [LinearMap.toMatrix_apply, adaptedInvariantSumBasis_inl, LinearEquiv.coe_coe,
    adaptedInvariantSumBasis_repr_inr]
  have hz : W.mkQ (ρ g (bW j : V)) = 0 := by
    exact (Submodule.Quotient.mk_eq_zero W).mpr (hW g _ (bW j).property)
  rw [hz, map_zero, Finsupp.zero_apply]

/-- The lower-right block is exactly the action on the original quotient. -/
theorem adaptedInvariantSumBasis_toMatrix_inr_inr {r q : ℕ}
    (ρ : G →* (V ≃ₗ[F] V)) (W Q : Submodule F V) (h : IsCompl W Q)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W)
    (bW : Module.Basis (Fin r) F W) (bQ : Module.Basis (Fin q) F (V ⧸ W))
    (g : G) (i j : Fin q) :
    LinearMap.toMatrix (adaptedInvariantSumBasis W Q h bW bQ)
        (adaptedInvariantSumBasis W Q h bW bQ) (ρ g).toLinearMap (Sum.inr i) (Sum.inr j) =
      LinearMap.toMatrix bQ bQ (invariantQuotientAction ρ W hW g).toLinearMap i j := by
  simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, adaptedInvariantSumBasis_repr_inr]
  rw [← invariantQuotientAction_mkQ ρ W hW g,
    adaptedInvariantSumBasis_mkQ_inr]

/-- The joined basis has the literal finite ordering with the subspace first. -/
noncomputable def adaptedInvariantBasis {r q : ℕ} (W Q : Submodule F V)
    (h : IsCompl W Q) (bW : Module.Basis (Fin r) F W)
    (bQ : Module.Basis (Fin q) F (V ⧸ W)) : Module.Basis (Fin (r + q)) F V :=
  (adaptedInvariantSumBasis W Q h bW bQ).reindex finSumFinEquiv

/-- Two actual triangular diagonal blocks assemble to one actual triangular basis.
The unrestricted upper-right block causes no obstruction. -/
theorem adaptedInvariantBasis_upperTriangular {r q : ℕ}
    (ρ : G →* (V ≃ₗ[F] V)) (W Q : Submodule F V) (h : IsCompl W Q)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W)
    (bW : Module.Basis (Fin r) F W) (bQ : Module.Basis (Fin q) F (V ⧸ W))
    (g : G)
    (hr : (LinearMap.toMatrix bW bW (invariantRestrictionAction ρ W hW g).toLinearMap).IsUpperTriangular)
    (hq : (LinearMap.toMatrix bQ bQ (invariantQuotientAction ρ W hW g).toLinearMap).IsUpperTriangular) :
    (LinearMap.toMatrix (adaptedInvariantBasis W Q h bW bQ)
      (adaptedInvariantBasis W Q h bW bQ) (ρ g).toLinearMap).IsUpperTriangular := by
  intro i j hij
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  simp only [adaptedInvariantBasis, LinearMap.toMatrix_apply,
    Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
    Equiv.symm_apply_apply]
  rw [← LinearMap.toMatrix_apply]
  cases i' with
  | inl i =>
    cases j' with
    | inl j =>
      rw [adaptedInvariantSumBasis_toMatrix_inl_inl ρ W Q h hW bW bQ]
      exact hr (by change j.val < i.val; change j.val < i.val at hij; exact hij)
    | inr j =>
      change r + j.val < i.val at hij
      omega
  | inr i =>
    cases j' with
    | inl j => exact adaptedInvariantSumBasis_toMatrix_inr_inl ρ W Q h hW bW bQ g i j
    | inr j =>
      rw [adaptedInvariantSumBasis_toMatrix_inr_inr ρ W Q h hW bW bQ]
      exact hq (by change j.val < i.val; change r + j.val < r + i.val at hij; omega)

end Vtlean.Finitary
