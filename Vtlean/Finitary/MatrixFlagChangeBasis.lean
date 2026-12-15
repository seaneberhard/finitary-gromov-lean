import Vtlean.Finitary.ScalarUnipotentObstruction

/-! # Common lowered flags transport along actual scalar changes of coordinates -/

namespace Vtlean.Finitary

open Matrix

variable {G : Type*} [Group G]

/-- Pulling back a common complete lowered flag along an actual intertwining
linear equivalence preserves both endpoints and every lowered difference. -/
theorem hasUnipotentMatrixFlag_of_intertwining (R : Type*) [CommRing R] {n m : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (σ : G →* Matrix.GeneralLinearGroup (Fin m) R) (K : Subgroup G)
    (e : (Fin n → R) ≃ₗ[R] (Fin m → R))
    (hinter : ∀ g ∈ K, ∀ v, (σ g).val *ᵥ e v = e ((ρ g).val *ᵥ v))
    (hflag : HasUnipotentMatrixFlag R σ K) : HasUnipotentMatrixFlag R ρ K := by
  obtain ⟨l, V, hzero, hend, hstep⟩ := hflag
  refine ⟨l, fun i => (V i).comap e.toLinearMap, ?_, ?_, ?_⟩
  · change (V 0).comap e.toLinearMap = ⊥
    rw [hzero, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr e.injective
  · change (V l).comap e.toLinearMap = ⊤
    rw [hend, Submodule.comap_top]
  · intro i hi g hg v hv
    have h := hstep i hi g hg (e v) hv
    rw [hinter g hg, ← map_sub] at h
    exact h

/-- The flag property is invariant under an actual intertwining equivalence,
including coordinate spaces of different displayed dimensions. -/
theorem hasUnipotentMatrixFlag_iff_of_intertwining (R : Type*) [CommRing R] {n m : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (σ : G →* Matrix.GeneralLinearGroup (Fin m) R) (K : Subgroup G)
    (e : (Fin n → R) ≃ₗ[R] (Fin m → R))
    (hinter : ∀ g ∈ K, ∀ v, (σ g).val *ᵥ e v = e ((ρ g).val *ᵥ v)) :
    HasUnipotentMatrixFlag R ρ K ↔ HasUnipotentMatrixFlag R σ K := by
  constructor
  · apply hasUnipotentMatrixFlag_of_intertwining R σ ρ K e.symm
    intro g hg v
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, ← hinter g hg, LinearEquiv.apply_symm_apply]
  · exact hasUnipotentMatrixFlag_of_intertwining R ρ σ K e hinter

/-- An actual invertible scalar matrix induces the corresponding coordinate
linear equivalence, given by its literal matrix-vector multiplication. -/
def matrixCoordinateEquiv (R : Type*) [CommRing R] {n : ℕ}
    (C : Matrix.GeneralLinearGroup (Fin n) R) : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  (Matrix.GeneralLinearGroup.toLin C).toLinearEquiv

theorem matrixCoordinateEquiv_apply (R : Type*) [CommRing R] {n : ℕ}
    (C : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    matrixCoordinateEquiv R C v = C.val *ᵥ v := rfl

/-- Literal conjugation by a scalar change of basis, in the convention
`C⁻¹ ρ(g) C`. -/
def matrixConjugateHom (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (C : Matrix.GeneralLinearGroup (Fin n) R) :
    G →* Matrix.GeneralLinearGroup (Fin n) R :=
  (MulAut.conj C⁻¹).toMonoidHom.comp ρ

theorem matrixConjugateHom_apply (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (C : Matrix.GeneralLinearGroup (Fin n) R) (g : G) :
    matrixConjugateHom R ρ C g = C⁻¹ * ρ g * C := by
  simp [matrixConjugateHom]

/-- The actual matrix-coordinate equivalence intertwines the conjugated
and original actions. -/
theorem matrixConjugateHom_intertwining (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (C : Matrix.GeneralLinearGroup (Fin n) R) (g : G) (v : Fin n → R) :
    (matrixConjugateHom R ρ C g).val *ᵥ matrixCoordinateEquiv R C⁻¹ v =
      matrixCoordinateEquiv R C⁻¹ ((ρ g).val *ᵥ v) := by
  rw [matrixCoordinateEquiv_apply, matrixCoordinateEquiv_apply, matrixConjugateHom_apply,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
  simp [mul_assoc]

/-- Common lowered flags are unchanged by an arbitrary actual invertible
scalar change of basis. The matrix need not be defined over the integers. -/
theorem hasUnipotentMatrixFlag_matrixConjugateHom_iff (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) (K : Subgroup G)
    (C : Matrix.GeneralLinearGroup (Fin n) R) :
    HasUnipotentMatrixFlag R (matrixConjugateHom R ρ C) K ↔
      HasUnipotentMatrixFlag R ρ K := by
  exact (hasUnipotentMatrixFlag_iff_of_intertwining R ρ (matrixConjugateHom R ρ C) K
    (matrixCoordinateEquiv R C⁻¹) (fun g _ v => matrixConjugateHom_intertwining R ρ C g v)).symm

end Vtlean.Finitary
