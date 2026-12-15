import Vtlean.Finitary.MatrixFlagChangeBasis
import Mathlib.LinearAlgebra.FixedSubmodule

/-! # Actual restriction and quotient actions on an invariant subspace -/

namespace Vtlean.Finitary

open Matrix
open scoped Pointwise

variable {G R V : Type*} [Group G] [CommRing R]
  [AddCommGroup V] [Module R V]

/-- The actual linear action associated to a matrix representation. -/
def matrixLinearAction {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    G →* ((Fin n → R) ≃ₗ[R] (Fin n → R)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin n → R)).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ)

theorem matrixLinearAction_apply {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) (g : G) (v : Fin n → R) :
    matrixLinearAction ρ g v = (ρ g).val *ᵥ v := rfl

/-- Invariance under the actual inverses upgrades inclusion to equality. -/
theorem invariantSubspace_map_eq (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) (g : G) :
    W.map (ρ g).toLinearMap = W := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact hW g v hv
  · intro v hv
    refine ⟨ρ g⁻¹ v, hW g⁻¹ v hv, ?_⟩
    simp

/-- The original action, with its proved invariance, maps into the actual
subspace stabilizer. -/
def invariantStabilizerAction (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) :
    G →* MulAction.stabilizer (V ≃ₗ[R] V) W where
  toFun g := ⟨ρ g, Submodule.mem_stabilizer_submodule_iff_map_eq.mpr
    (invariantSubspace_map_eq ρ W hW g)⟩
  map_one' := Subtype.ext (ρ.map_one)
  map_mul' g h := Subtype.ext (ρ.map_mul g h)

theorem invariantStabilizerAction_val (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) (g : G) :
    (invariantStabilizerAction ρ W hW g).val = ρ g := rfl

/-- Restriction is a genuine group representation on the original subspace. -/
def invariantRestrictionAction (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) : G →* (W ≃ₗ[R] W) where
  toFun g := (ρ g).ofSubmodules W W (invariantSubspace_map_eq ρ W hW g)
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp

theorem invariantRestrictionAction_apply (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) (g : G) (v : W) :
    (invariantRestrictionAction ρ W hW g v : V) = ρ g (v : V) := rfl

/-- The quotient representation uses the actual stabilizer of the same
subspace and the actual quotient equivalence. -/
def invariantQuotientAction (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) : G →* ((V ⧸ W) ≃ₗ[R] (V ⧸ W)) :=
  (LinearEquiv.reduce W).comp (invariantStabilizerAction ρ W hW)

theorem invariantQuotientAction_mkQ (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) (g : G) (v : V) :
    invariantQuotientAction ρ W hW g (W.mkQ v) = W.mkQ (ρ g v) := rfl

/-- The actual inclusion intertwines the restricted and original actions. -/
theorem invariantRestrictionAction_subtype (ρ : G →* (V ≃ₗ[R] V))
    (W : Submodule R V) (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) (g : G) :
    W.subtype.comp (invariantRestrictionAction ρ W hW g).toLinearMap =
      (ρ g).toLinearMap.comp W.subtype := by
  ext v
  rfl

/-- The actual quotient map intertwines the original and quotient actions. -/
theorem invariantQuotientAction_intertwining (ρ : G →* (V ≃ₗ[R] V))
    (W : Submodule R V) (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) (g : G) :
    (invariantQuotientAction ρ W hW g).toLinearMap.comp W.mkQ =
      W.mkQ.comp (ρ g).toLinearMap := by
  ext v
  rfl

end Vtlean.Finitary
