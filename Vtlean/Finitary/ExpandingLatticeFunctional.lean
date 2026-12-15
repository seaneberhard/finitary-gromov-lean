import Vtlean.Finitary.IntegralSpectralExpansion
import Mathlib.LinearAlgebra.Matrix.Dual

/-! # Actual expanding scalar characters on the original integral lattice -/

namespace Vtlean.Finitary

open Matrix
open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- An actual complex matrix eigenvalue is also an eigenvalue of the
transpose. A nonzero transpose eigenvector defines a genuine scalar
eigenfunctional by the bilinear dot product, without complex conjugation. -/
theorem exists_matrix_eigenfunctional {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (ν : ℂ)
    (heigen : Module.End.HasEigenvalue M.mulVecLin ν) :
    ∃ ℓ : (Fin n → ℂ) →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ v, ℓ (M *ᵥ v) = ν * ℓ v := by
  have htranspose : Module.End.HasEigenvalue Mᵀ.mulVecLin ν := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
      Matrix.charpoly_transpose]
    simpa only [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin] using heigen
  obtain ⟨w, hw⟩ := htranspose.exists_hasEigenvector
  refine ⟨dotProductEquiv ℂ (Fin n) w, ?_, ?_⟩
  · intro hzero
    apply hw.2
    apply (dotProductEquiv ℂ (Fin n)).injective
    rw [hzero, map_zero]
  · intro v
    change w ⬝ᵥ (M *ᵥ v) = ν * (w ⬝ᵥ v)
    have hdot : w ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ w) := by
      simpa only [Matrix.transpose_transpose] using Matrix.dotProduct_transpose_mulVec Mᵀ w v
    have hweq : Mᵀ *ᵥ w = ν • w := hw.apply_eq_smul
    rw [hdot, hweq, dotProduct_smul, dotProduct_comm]
    rfl

/-- Each literal integral basis vector maps to the matching standard scalar
coordinate vector under the actual lattice embedding. -/
theorem scalarIntegralCoordinates_basis {n : ℕ} (A : Subgroup G) [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (i : Fin n) :
    scalarIntegralCoordinates ℂ b (b i) = Pi.single i 1 := by
  ext j
  simp [scalarIntegralCoordinates, intCoordinateCast, Module.Basis.equivFun_self,
    Pi.single_apply, eq_comm]

/-- A nonzero scalar functional cannot vanish on the entire actual integral
lattice: one of its literal integral basis vectors already has nonzero image. -/
theorem exists_basis_nonzero_scalarFunctional {n : ℕ} (A : Subgroup G) [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (ℓ : (Fin n → ℂ) →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0) :
    ∃ i : Fin n, ℓ (scalarIntegralCoordinates ℂ b (b i)) ≠ 0 := by
  by_contra h
  push Not at h
  apply hℓ
  apply (Pi.basisFun ℂ (Fin n)).ext
  intro i
  simpa only [scalarIntegralCoordinates_basis, Pi.basisFun_apply, LinearMap.zero_apply] using h i

/-- An actual eigenvalue of scalar conjugation supplies an actual nonzero
integral-linear map of the original abelian lattice. It intertwines literal
conjugation by the specified group element with multiplication by the eigenvalue. -/
theorem exists_integral_conjugation_eigenfunctional {n : ℕ} (A : Subgroup G)
    [A.Normal] [IsMulCommutative A] (b : Module.Basis (Fin n) ℤ (Additive A))
    (g : G) (ν : ℂ)
    (heigen : Module.End.HasEigenvalue (scalarIntegralConjugation ℂ A b g).val.mulVecLin ν) :
    ∃ (ψ : Additive A →ₗ[ℤ] ℂ) (i : Fin n), ψ (b i) ≠ 0 ∧
      ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x := by
  obtain ⟨ℓ, hℓ, haction⟩ := exists_matrix_eigenfunctional _ ν heigen
  obtain ⟨i, hi⟩ := exists_basis_nonzero_scalarFunctional A b ℓ hℓ
  let ψ := (ℓ.restrictScalars ℤ).comp (scalarIntegralCoordinates ℂ b)
  refine ⟨ψ, i, hi, ?_⟩
  intro x
  change ℓ (scalarIntegralCoordinates ℂ b (abelianConjugationLinear A g x)) =
    ν * ℓ (scalarIntegralCoordinates ℂ b x)
  rw [← scalarIntegralConjugation_mulVec]
  exact haction _

/-- The actual conditional spectral alternative now also supplies a genuine
expanding scalar lattice character and an actual nonzero basis translation. -/
theorem nonVN_exists_expanding_lattice_character_of_triangular
    {n : ℕ} (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    [K.FiniteIndex] [Group.FG K] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular) :
    ∃ g ∈ K, ∃ (ν : ℂ) (ψ : Additive A →ₗ[ℤ] ℂ) (i : Fin n),
      1 < ‖ν‖ ∧ ψ (b i) ≠ 0 ∧
      ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x := by
  obtain ⟨g, hg, ν, hnorm, _, _, heigen⟩ :=
    nonVN_exists_expanding_eigenvalue_of_triangular A K b hnon hQuot C htri
  obtain ⟨ψ, i, hi, haction⟩ := exists_integral_conjugation_eigenfunctional A b g ν heigen
  exact ⟨g, hg, ν, ψ, i, hnorm, hi, haction⟩

end Vtlean.Finitary
