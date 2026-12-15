import Vtlean.Finitary.ScalarUnipotentObstruction
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Concrete upper unitriangular matrices give the prohibited common flag -/

namespace Vtlean.Finitary

open Matrix
open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- The submodule of vectors supported in the first `i` coordinates. -/
def initialCoordinateSubmodule (R : Type*) [CommRing R] (n i : ℕ) :
    Submodule R (Fin n → R) where
  carrier := {v | ∀ j, i ≤ j.val → v j = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j hj; simp [hx j hj, hy j hj]
  smul_mem' := by intro r x hx j hj; simp [hx j hj]

theorem initialCoordinateSubmodule_zero (R : Type*) [CommRing R] (n : ℕ) :
    initialCoordinateSubmodule R n 0 = ⊥ := by
  ext v
  simp [initialCoordinateSubmodule, funext_iff]

theorem initialCoordinateSubmodule_top (R : Type*) [CommRing R] (n : ℕ) :
    initialCoordinateSubmodule R n n = ⊤ := by
  ext v
  simp only [initialCoordinateSubmodule, Submodule.mem_mk,
    Submodule.mem_top, iff_true]
  intro j hj
  exact False.elim ((Nat.not_le_of_gt j.isLt) hj)

/-- Each upper triangular matrix with unit diagonal lowers the same actual
standard flag after subtracting the identity action. -/
theorem unitriangular_difference_mem_initialCoordinateSubmodule
    (R : Type*) [CommRing R] {n i : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (htri : M.IsUpperTriangular) (hdiag : ∀ j, M j j = 1)
    (v : Fin n → R) (hv : v ∈ initialCoordinateSubmodule R n (i + 1)) :
    M *ᵥ v - v ∈ initialCoordinateSubmodule R n i := by
  intro j hj
  change (M *ᵥ v) j - v j = 0
  apply sub_eq_zero.mpr
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [hdiag, one_mul]
  · intro k _ hkj
    by_cases hlt : k < j
    · rw [htri hlt, zero_mul]
    · have hjk : j < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hkj)
      have hk : i + 1 ≤ k.val := by omega
      rw [hv k hk, mul_zero]
  · simp

/-- A representation contained in upper unitriangular matrices has an
actual complete common lowered flag. -/
theorem hasUnipotentMatrixFlag_of_unitriangular
    (R : Type*) [CommRing R] {H : Type*} [Group H] {n : ℕ}
    (ρ : H →* Matrix.GeneralLinearGroup (Fin n) R) (K : Subgroup H)
    (htri : ∀ g ∈ K, (ρ g).val.IsUpperTriangular)
    (hdiag : ∀ g ∈ K, ∀ j, (ρ g).val j j = 1) : HasUnipotentMatrixFlag R ρ K := by
  refine ⟨n, initialCoordinateSubmodule R n, initialCoordinateSubmodule_zero R n,
    initialCoordinateSubmodule_top R n, ?_⟩
  intro i _ g hg v hv
  exact unitriangular_difference_mem_initialCoordinateSubmodule R _ (htri g hg)
    (hdiag g hg) v hv

/-- For the actual non-VN action, no finite-index acting subgroup consists
entirely of upper unitriangular matrices in the displayed scalar coordinates. -/
theorem nonVN_not_scalar_unitriangular (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (A K : Subgroup G) [A.Normal] [IsMulCommutative A] [K.FiniteIndex]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (hnon : ¬ Group.IsVirtuallyNilpotent G)
    (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A)) :
    ¬ ((∀ g ∈ K, (scalarIntegralConjugation R A b g).val.IsUpperTriangular) ∧
      ∀ g ∈ K, ∀ j, (scalarIntegralConjugation R A b g).val j j = 1) := by
  rintro ⟨htri, hdiag⟩
  exact nonVN_no_scalar_unipotent_flag R A K b hnon hQuot
    (hasUnipotentMatrixFlag_of_unitriangular R _ K htri hdiag)

end Vtlean.Finitary
