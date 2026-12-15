import Vtlean.Finitary.TriangularNonVNObstruction
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-! # Infinite-order triangular characters are actual integral characteristic roots -/

namespace Vtlean.Finitary

open Matrix Polynomial
open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- Every diagonal entry of an upper triangular matrix is an actual root
of its characteristic polynomial. -/
theorem upperTriangular_diagonal_isRoot (R : Type*) [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (htri : M.IsUpperTriangular) (j : Fin n) :
    M.charpoly.IsRoot (M j j) := by
  rw [Matrix.charpoly_of_isUpperTriangular M htri]
  change Polynomial.eval (M j j) (∏ i : Fin n, (X - C (M i i))) = 0
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp

/-- Actual matrix conjugation preserves the characteristic polynomial,
using the same invertible scalar change of basis as the flag transport. -/
theorem matrixConjugateHom_charpoly (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (C : Matrix.GeneralLinearGroup (Fin n) R) (g : G) :
    (matrixConjugateHom R ρ C g).val.charpoly = (ρ g).val.charpoly := by
  rw [matrixConjugateHom_apply, Units.val_mul, Units.val_mul]
  simp

/-- The characteristic polynomial of the actual scalar action is exactly
the coefficient cast of the actual integral conjugation matrix polynomial. -/
theorem scalarIntegralConjugation_charpoly (R : Type*) [CommRing R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (g : G) :
    (scalarIntegralConjugation R A b g).val.charpoly =
      (integralConjugation A b g).val.charpoly.map (Int.castRingHom R) := by
  rw [scalarIntegralConjugation_val, Matrix.charpoly_map]

/-- A root of the actual coefficient-cast integral characteristic polynomial
is an algebraic integer: the literal monic matrix polynomial is its witness. -/
theorem isIntegral_of_integral_matrix_charpoly_root (R : Type*) [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (μ : R)
    (hroot : (M.charpoly.map (Int.castRingHom R)).IsRoot μ) : IsIntegral ℤ μ := by
  refine ⟨M.charpoly, Matrix.charpoly_monic M, ?_⟩
  change Polynomial.eval₂ (Int.castRingHom R) μ M.charpoly = 0
  rw [← Polynomial.eval_map]
  exact hroot

/-- The actual triangular diagonal, in an arbitrary scalar basis, is a root
of the original integral action's characteristic polynomial and is integral. -/
theorem scalar_triangular_diagonal_integral_root (R : Type*) [CommRing R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (C : Matrix.GeneralLinearGroup (Fin n) R) (g : G)
    (htri : (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val.IsUpperTriangular)
    (j : Fin n) :
    let μ := (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val j j
    ((integralConjugation A b g).val.charpoly.map (Int.castRingHom R)).IsRoot μ ∧
      IsIntegral ℤ μ := by
  have hroot := upperTriangular_diagonal_isRoot R _ htri j
  rw [matrixConjugateHom_charpoly, scalarIntegralConjugation_charpoly] at hroot
  exact ⟨hroot, isIntegral_of_integral_matrix_charpoly_root R _ _ hroot⟩

/-- Over a scalar domain this same diagonal is an actual eigenvalue of the
original matrix-vector linear map, not only of the conjugated coordinates. -/
theorem scalar_triangular_diagonal_hasEigenvalue
    (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (C : Matrix.GeneralLinearGroup (Fin n) R) (g : G)
    (htri : (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val.IsUpperTriangular)
    (j : Fin n) :
    Module.End.HasEigenvalue (scalarIntegralConjugation R A b g).val.mulVecLin
      ((matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val j j) := by
  apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
  rw [Matrix.charpoly_mulVecLin, ← matrixConjugateHom_charpoly R _ C g]
  exact upperTriangular_diagonal_isRoot R _ htri j

/-- On the actual triangular acting subgroup the diagonal root is a unit:
the inverse diagonal is supplied by the actual inverse group element. -/
theorem scalar_triangular_diagonal_isUnit (R : Type*) [CommRing R] {n : ℕ}
    (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (C : Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val.IsUpperTriangular)
    (g : G) (hg : g ∈ K) (j : Fin n) :
    IsUnit ((matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val j j) := by
  let σ := (matrixConjugateHom R (scalarIntegralConjugation R A b) C).comp K.subtype
  have htriK : ∀ k : K, (σ k).val.IsUpperTriangular := fun k => htri k k.property
  exact (triangularDiagonalUnit R σ htriK ⟨g, hg⟩ j).isUnit

/-- Combining the retained non-VN condition with an actual triangularization
gives an actual infinite-order algebraic integer eigenvalue. Expansion and
the existence of a triangularization remain separate unfinished inputs. -/
theorem nonVN_exists_infiniteOrder_integral_eigenvalue_of_triangular
    (R : Type*) [CommRing R] [IsDomain R] [CharZero R] {n : ℕ}
    (A K : Subgroup G) [A.Normal] [IsMulCommutative A] [K.FiniteIndex] [Group.FG K]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val.IsUpperTriangular) :
    ∃ g ∈ K, ∃ μ : R, ¬ IsOfFinOrder μ ∧ IsUnit μ ∧ μ ≠ 0 ∧ IsIntegral ℤ μ ∧
      ((integralConjugation A b g).val.charpoly.map (Int.castRingHom R)).IsRoot μ ∧
      Module.End.HasEigenvalue (scalarIntegralConjugation R A b g).val.mulVecLin μ := by
  obtain ⟨g, hg, j, horder⟩ :=
    nonVN_exists_infiniteOrder_triangular_diagonal R A K b hnon hQuot C htri
  obtain ⟨hroot, hint⟩ := scalar_triangular_diagonal_integral_root R A b C g (htri g hg) j
  have hunit := scalar_triangular_diagonal_isUnit R A K b C htri g hg j
  exact ⟨g, hg, _, horder, hunit, hunit.ne_zero, hint, hroot,
    scalar_triangular_diagonal_hasEigenvalue R A b C g (htri g hg) j⟩

end Vtlean.Finitary
