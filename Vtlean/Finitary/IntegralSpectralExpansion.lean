import Vtlean.Finitary.KroneckerExpansion
import Vtlean.Finitary.TriangularIntegralEigenvalue

/-! # Expanding eigenvalues of the literal integral conjugation action -/

namespace Vtlean.Finitary

open Matrix Polynomial
open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- An infinite-order nonzero characteristic root of an actual integral
matrix gives an actual expanding complex root and eigenvalue of that same
matrix after scalar transport. The expanding value may be a different conjugate. -/
theorem integral_matrix_exists_expanding_eigenvalue
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (μ : ℂ)
    (hμzero : μ ≠ 0) (hμorder : ¬ IsOfFinOrder μ)
    (hroot : (M.charpoly.map (Int.castRingHom ℂ)).IsRoot μ) :
    ∃ ν : ℂ, 1 < ‖ν‖ ∧ IsIntegral ℤ ν ∧
      (M.charpoly.map (Int.castRingHom ℂ)).IsRoot ν ∧
      Module.End.HasEigenvalue (M.map (Int.castRingHom ℂ)).mulVecLin ν := by
  obtain ⟨ν, hnorm, hrootν, hint⟩ := exists_expanding_integral_polynomial_root μ hμzero
    (isIntegral_of_integral_matrix_charpoly_root ℂ M μ hroot) hμorder M.charpoly hroot
  refine ⟨ν, hnorm, hint, hrootν, ?_⟩
  apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
  rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_map]
  exact hrootν

/-- If all actual complex characteristic roots of an integral matrix are
bounded by one, every nonzero root has finite multiplicative order. -/
theorem integral_matrix_root_finiteOrder_of_norm_le_one
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hbound : ∀ ν : ℂ, (M.charpoly.map (Int.castRingHom ℂ)).IsRoot ν → ‖ν‖ ≤ 1)
    (μ : ℂ) (hμzero : μ ≠ 0)
    (hroot : (M.charpoly.map (Int.castRingHom ℂ)).IsRoot μ) : IsOfFinOrder μ := by
  by_contra horder
  obtain ⟨ν, hnorm, _, hrootν, _⟩ := integral_matrix_exists_expanding_eigenvalue M μ hμzero horder hroot
  exact (not_lt_of_ge (hbound ν hrootν)) hnorm

/-- Under an actual scalar triangularization, original non-VN now forces
an actual expanding eigenvalue of literal original integral conjugation. -/
theorem nonVN_exists_expanding_eigenvalue_of_triangular
    {n : ℕ} (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    [K.FiniteIndex] [Group.FG K] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular) :
    ∃ g ∈ K, ∃ ν : ℂ, 1 < ‖ν‖ ∧ IsIntegral ℤ ν ∧
      ((integralConjugation A b g).val.charpoly.map (Int.castRingHom ℂ)).IsRoot ν ∧
      Module.End.HasEigenvalue (scalarIntegralConjugation ℂ A b g).val.mulVecLin ν := by
  obtain ⟨g, hg, μ, horder, _, hzero, _, hroot, _⟩ :=
    nonVN_exists_infiniteOrder_integral_eigenvalue_of_triangular ℂ A K b hnon hQuot C htri
  obtain ⟨ν, hnorm, hint, hrootν, heigen⟩ :=
    integral_matrix_exists_expanding_eigenvalue (integralConjugation A b g).val μ hzero horder hroot
  refine ⟨g, hg, ν, hnorm, hint, hrootν, ?_⟩
  rw [scalarIntegralConjugation_val]
  exact heigen

/-- The expanding eigenvalue can be taken at an element of any prescribed
finite generating set of the actual triangular acting subgroup. -/
theorem nonVN_exists_expanding_generator_eigenvalue_of_triangular
    {n : ℕ} (A K : Subgroup G) [A.Normal] [IsMulCommutative A] [K.FiniteIndex]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular)
    (S : Finset K) (hgen : Subgroup.closure (S : Set K) = ⊤) :
    ∃ g ∈ S, ∃ ν : ℂ, 1 < ‖ν‖ ∧ IsIntegral ℤ ν ∧
      ((integralConjugation A b g.val).val.charpoly.map (Int.castRingHom ℂ)).IsRoot ν ∧
      Module.End.HasEigenvalue (scalarIntegralConjugation ℂ A b g.val).val.mulVecLin ν := by
  obtain ⟨g, hg, j, horder⟩ :=
    nonVN_generator_has_infiniteOrder_triangular_diagonal ℂ A K b hnon hQuot C htri S hgen
  obtain ⟨hroot, _⟩ := scalar_triangular_diagonal_integral_root ℂ A b C g.val (htri g g.property) j
  have hzero := (scalar_triangular_diagonal_isUnit ℂ A K b C htri g g.property j).ne_zero
  obtain ⟨ν, hnorm, hint, hrootν, heigen⟩ :=
    integral_matrix_exists_expanding_eigenvalue (integralConjugation A b g.val).val _ hzero horder hroot
  refine ⟨g, hg, ν, hnorm, hint, hrootν, ?_⟩
  rw [scalarIntegralConjugation_val]
  exact heigen

/-- There is now no further number-theoretic gap in this direction: absence
of an expanding eigenvalue, together with an actual finite-index scalar
triangularization, forces the original group VN. -/
theorem isVirtuallyNilpotent_of_triangular_no_expanding_eigenvalue
    {n : ℕ} (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    [K.FiniteIndex] [Group.FG K] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular)
    (hbound : ∀ g ∈ K, ∀ ν : ℂ,
      Module.End.HasEigenvalue (scalarIntegralConjugation ℂ A b g).val.mulVecLin ν → ‖ν‖ ≤ 1) :
    Group.IsVirtuallyNilpotent G := by
  by_contra hnon
  obtain ⟨g, hg, ν, hnorm, _, _, heigen⟩ :=
    nonVN_exists_expanding_eigenvalue_of_triangular A K b hnon hQuot C htri
  exact (not_lt_of_ge (hbound g hg ν heigen)) hnorm

/-- Polycyclicity supplies finite generation of every actual finite-index
acting subgroup for the expanding-eigenvalue bridge. -/
theorem IsPolycyclic.nonVN_exists_expanding_eigenvalue_of_triangular
    (hpoly : IsPolycyclic G) {n : ℕ} (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    [K.FiniteIndex] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular) :
    ∃ g ∈ K, ∃ ν : ℂ, 1 < ‖ν‖ ∧ IsIntegral ℤ ν ∧
      ((integralConjugation A b g).val.charpoly.map (Int.castRingHom ℂ)).IsRoot ν ∧
      Module.End.HasEigenvalue (scalarIntegralConjugation ℂ A b g).val.mulVecLin ν := by
  have : Group.FG K := (IsPolycyclic.of_injective K.subtype Subtype.val_injective hpoly).fg
  exact Vtlean.Finitary.nonVN_exists_expanding_eigenvalue_of_triangular A K b hnon hQuot C htri

/-- The selected actual integral action now has an expanding-eigenvalue
alternative on every actual finite-index scalar triangularization. -/
theorem IsJustNonVirtuallyNilpotent.exists_integral_action_expanding_alternative
    (h : IsJustNonVirtuallyNilpotent G) (hpoly : IsPolycyclic G) :
    ∃ (A : Subgroup G) (_hA : A.Normal) (_hComm : IsMulCommutative A),
      Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧ Group.IsVirtuallyNilpotent (G ⧸ A) ∧
      ∃ (n : ℕ) (_ : 0 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
        Infinite (integralConjugation A b).range ∧
        IsPolycyclic (integralConjugation A b).range ∧
        Group.IsVirtuallyNilpotent (integralConjugation A b).range ∧
        ∀ (K : Subgroup G) [K.FiniteIndex] (C : Matrix.GeneralLinearGroup (Fin n) ℂ),
          (∀ g ∈ K, (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular) →
          ∃ g ∈ K, ∃ ν : ℂ, 1 < ‖ν‖ ∧ IsIntegral ℤ ν ∧
            ((integralConjugation A b g).val.charpoly.map (Int.castRingHom ℂ)).IsRoot ν ∧
            Module.End.HasEigenvalue (scalarIntegralConjugation ℂ A b g).val.mulVecLin ν := by
  obtain ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPC, hVN⟩ :=
    h.exists_integral_matrix_action_reduction hpoly
  have := hA
  have := hComm
  refine ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPC, hVN, ?_⟩
  intro K hK C htri
  exact hpoly.nonVN_exists_expanding_eigenvalue_of_triangular A K b h.1 hQuot C htri

/-- The full original VP-but-non-VN input supplies the same actual normal
core, just-non-VN quotient and lattice action, with the conditional expanding
alternative. An actual triangularization and a growth witness are still needed. -/
theorem exists_virtuallyPolycyclic_nonVN_expanding_alternative
    (hpoly : IsVirtuallyPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ (P : Subgroup G) (_hP : P.Normal), P.FiniteIndex ∧ IsPolycyclic P ∧
      ∃ (M : Subgroup P) (_hM : M.Normal), IsPolycyclic (P ⧸ M) ∧
        IsJustNonVirtuallyNilpotent (P ⧸ M) ∧
        ∃ (A : Subgroup (P ⧸ M)) (_hA : A.Normal) (_hComm : IsMulCommutative A),
          Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧
          Group.IsVirtuallyNilpotent ((P ⧸ M) ⧸ A) ∧
          ∃ (n : ℕ) (_ : 0 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
            Infinite (integralConjugation A b).range ∧
            IsPolycyclic (integralConjugation A b).range ∧
            Group.IsVirtuallyNilpotent (integralConjugation A b).range ∧
            ∀ (K : Subgroup (P ⧸ M)) [K.FiniteIndex] (C : Matrix.GeneralLinearGroup (Fin n) ℂ),
              (∀ g ∈ K, (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular) →
              ∃ g ∈ K, ∃ ν : ℂ, 1 < ‖ν‖ ∧ IsIntegral ℤ ν ∧
                ((integralConjugation A b g).val.charpoly.map (Int.castRingHom ℂ)).IsRoot ν ∧
                Module.End.HasEigenvalue (scalarIntegralConjugation ℂ A b g).val.mulVecLin ν := by
  obtain ⟨P, hP, hindex, hPC, hnon⟩ := hpoly.exists_nonVN_normal_core hG
  obtain ⟨M, hM, hPCQ, hQ⟩ := exists_polycyclic_justNonVirtuallyNilpotent_quotient hPC hnon
  exact ⟨P, hP, hindex, hPC, M, hM, hPCQ, hQ,
    hQ.exists_integral_action_expanding_alternative hPCQ⟩

end Vtlean.Finitary
