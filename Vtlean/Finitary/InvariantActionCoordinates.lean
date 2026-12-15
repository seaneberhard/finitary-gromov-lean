import Vtlean.Finitary.InvariantLinearActions
import Vtlean.Finitary.MatrixImageInvariantReduction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Actual finite coordinates for restriction and quotient representations -/

namespace Vtlean.Finitary

open Matrix

variable {G R V : Type*} [Group G] [CommRing R]
  [AddCommGroup V] [Module R V]

/-- A chosen actual finite basis expresses the same action as invertible matrices. -/
noncomputable def linearActionCoordinates {n : ℕ} (b : Module.Basis (Fin n) R V)
    (ρ : G →* (V ≃ₗ[R] V)) : G →* GeneralLinearGroup (Fin n) R :=
  (GeneralLinearGroup.toLin' b).symm.toMonoidHom.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R V).symm.toMonoidHom.comp ρ)

/-- The coordinate formula holds for every original vector. -/
theorem linearActionCoordinates_mulVec {n : ℕ} (b : Module.Basis (Fin n) R V)
    (ρ : G →* (V ≃ₗ[R] V)) (g : G) (v : V) :
    (linearActionCoordinates b ρ g).val *ᵥ b.equivFun v = b.equivFun (ρ g v) := by
  have h := (GeneralLinearGroup.toLin' b).apply_symm_apply
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R V).symm (ρ g))
  have hx : (GeneralLinearGroup.toLin' b (linearActionCoordinates b ρ g)).toLinearEquiv v =
      ρ g v := congrArg (fun e => e.toLinearEquiv v) h
  rw [GeneralLinearGroup.toLin'_apply] at hx
  have hc := congrArg b.equivFun hx
  simpa only [Fintype.linearCombination_apply, ← Module.Basis.equivFun_symm_apply,
    LinearEquiv.apply_symm_apply, Module.Basis.equivFun_apply] using hc

/-- Coordinate transport retains the exact kernel of the original linear action. -/
theorem linearActionCoordinates_ker {n : ℕ} (b : Module.Basis (Fin n) R V)
    (ρ : G →* (V ≃ₗ[R] V)) : (linearActionCoordinates b ρ).ker = ρ.ker := by
  ext g
  simp [linearActionCoordinates, MonoidHom.mem_ker]

/-- Restriction in a chosen actual basis of the original invariant subspace. -/
noncomputable def invariantRestrictionCoordinates {n : ℕ}
    (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) (b : Module.Basis (Fin n) R W) :
    G →* GeneralLinearGroup (Fin n) R :=
  linearActionCoordinates b (invariantRestrictionAction ρ W hW)

/-- Quotient coordinates use the actual quotient of that same invariant subspace. -/
noncomputable def invariantQuotientCoordinates {n : ℕ}
    (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) (b : Module.Basis (Fin n) R (V ⧸ W)) :
    G →* GeneralLinearGroup (Fin n) R :=
  linearActionCoordinates b (invariantQuotientAction ρ W hW)

theorem invariantRestrictionCoordinates_mulVec {n : ℕ}
    (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) (b : Module.Basis (Fin n) R W)
    (g : G) (v : W) :
    (invariantRestrictionCoordinates ρ W hW b g).val *ᵥ b.equivFun v =
      b.equivFun (invariantRestrictionAction ρ W hW g v) :=
  linearActionCoordinates_mulVec b _ g v

theorem invariantQuotientCoordinates_mulVec_mkQ {n : ℕ}
    (ρ : G →* (V ≃ₗ[R] V)) (W : Submodule R V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) (b : Module.Basis (Fin n) R (V ⧸ W))
    (g : G) (v : V) :
    (invariantQuotientCoordinates ρ W hW b g).val *ᵥ b.equivFun (W.mkQ v) =
      b.equivFun (W.mkQ (ρ g v)) :=
  linearActionCoordinates_mulVec b _ g (W.mkQ v)

section Field

variable {F : Type*} [Field F] [Module F V] [FiniteDimensional F V]

/-- A nonzero proper subspace gives two positive strictly smaller dimensions,
whose sum is the original dimension. -/
theorem properSubspace_finrank_split (W : Submodule F V) (hbot : W ≠ ⊥) (htop : W ≠ ⊤) :
    0 < Module.finrank F W ∧ 0 < Module.finrank F (V ⧸ W) ∧
      Module.finrank F W < Module.finrank F V ∧
      Module.finrank F (V ⧸ W) < Module.finrank F V ∧
      Module.finrank F W + Module.finrank F (V ⧸ W) = Module.finrank F V := by
  have hr : 0 < Module.finrank F W := by
    exact Nat.pos_of_ne_zero (fun h => hbot (Submodule.finrank_eq_zero.mp h))
  have hq : 0 < Module.finrank F (V ⧸ W) := by
    have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr htop
    exact Module.finrank_pos
  have hsum := W.finrank_quotient_add_finrank
  exact ⟨hr, hq, Submodule.finrank_lt htop, by omega, by omega⟩

/-- Actual finite bases exist for both original spaces, with their exact ranks. -/
noncomputable def invariantSubspaceBasis (W : Submodule F V) :
    Module.Basis (Fin (Module.finrank F W)) F W := Module.finBasis F W

noncomputable def invariantQuotientBasis (W : Submodule F V) :
    Module.Basis (Fin (Module.finrank F (V ⧸ W))) F (V ⧸ W) := Module.finBasis F (V ⧸ W)

/-- Nilpotent acting groups give nilpotent actual coordinate images on both
the invariant subspace and its quotient. No generation premise is used. -/
theorem invariantCoordinateImages_nilpotent [Group.IsNilpotent G]
    (ρ : G →* (V ≃ₗ[F] V)) (W : Submodule F V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) :
    Group.IsNilpotent (invariantRestrictionCoordinates ρ W hW (invariantSubspaceBasis W)).range ∧
      Group.IsNilpotent (invariantQuotientCoordinates ρ W hW (invariantQuotientBasis W)).range :=
  ⟨Group.nilpotent_of_surjective _ (MonoidHom.rangeRestrict_surjective _),
    Group.nilpotent_of_surjective _ (MonoidHom.rangeRestrict_surjective _)⟩

end Field

end Vtlean.Finitary
