import Vtlean.Finitary.UnitriangularConjugationFlag

/-! # Actual diagonal characters of an upper triangular matrix action -/

namespace Vtlean.Finitary

open Matrix

variable {G : Type*} [Group G]

/-- Diagonal entries multiply individually for upper triangular matrices. -/
theorem upperTriangular_mul_diagonal (R : Type*) [CommRing R] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) R)
    (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) (j : Fin n) :
    (M * N) j j = M j j * N j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · intro k _ hkj
    by_cases hlt : k < j
    · rw [hM hlt, zero_mul]
    · have hjk : j < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hkj)
      rw [hN hjk, mul_zero]
  · simp

/-- Each actual diagonal entry is a scalar unit, with the corresponding
diagonal entry of the actual inverse group element as its inverse. -/
def triangularDiagonalUnit (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular) (g : G) (j : Fin n) : Rˣ where
  val := (ρ g).val j j
  inv := (ρ g⁻¹).val j j
  val_inv := by
    rw [← upperTriangular_mul_diagonal R _ _ (htri g) (htri g⁻¹),
      ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]
    simp
  inv_val := by
    rw [← upperTriangular_mul_diagonal R _ _ (htri g⁻¹) (htri g),
      ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]
    simp

theorem triangularDiagonalUnit_val (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular) (g : G) (j : Fin n) :
    (triangularDiagonalUnit R ρ htri g j).val = (ρ g).val j j := rfl

/-- All diagonal characters form one actual homomorphism into the abelian
group of scalar units. No simultaneous finite-order exponent is assumed. -/
def triangularDiagonalHom (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular) : G →* (Fin n → Rˣ) where
  toFun := triangularDiagonalUnit R ρ htri
  map_one' := by
    ext j
    simp [triangularDiagonalUnit]
  map_mul' g h := by
    ext j
    change (ρ (g * h)).val j j = (ρ g).val j j * (ρ h).val j j
    rw [map_mul, Units.val_mul]
    exact upperTriangular_mul_diagonal R _ _ (htri g) (htri h) j

theorem triangularDiagonalHom_val (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular) (g : G) (j : Fin n) :
    (triangularDiagonalHom R ρ htri g j).val = (ρ g).val j j := rfl

theorem mem_triangularDiagonalHom_ker_iff (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular) (g : G) :
    g ∈ (triangularDiagonalHom R ρ htri).ker ↔ ∀ j, (ρ g).val j j = 1 := by
  change triangularDiagonalHom R ρ htri g = 1 ↔ _
  constructor
  · intro h j
    exact congrArg (fun x : Fin n → Rˣ => (x j).val) h
  · intro h
    ext j
    exact h j

/-- The actual kernel of all diagonal characters acts upper unitriangularly
and therefore has the actual complete standard lowered flag. -/
theorem triangularDiagonalHom_ker_hasUnipotentMatrixFlag
    (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g, (ρ g).val.IsUpperTriangular) :
    HasUnipotentMatrixFlag R ρ (triangularDiagonalHom R ρ htri).ker := by
  apply hasUnipotentMatrixFlag_of_unitriangular R
  · intro g _; exact htri g
  · intro g hg
    exact (mem_triangularDiagonalHom_ker_iff R ρ htri g).mp hg

end Vtlean.Finitary
