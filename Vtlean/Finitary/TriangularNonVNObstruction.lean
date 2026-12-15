import Vtlean.Finitary.FiniteTriangularDiagonalKernel
import Vtlean.Finitary.MatrixFlagChangeBasis

/-! # Original non-VN conjugation forces an infinite-order triangular character -/

namespace Vtlean.Finitary

open Matrix
open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- A finite-index finitely generated triangular action with finite-order
diagonal entries gives a common lowered flag, after any actual scalar change
of basis. Both the new subgroup and the pulled-back flag are constructed. -/
theorem exists_finiteIndex_flag_of_conjugate_triangular
    (R : Type*) [CommRing R] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) (K : Subgroup G)
    [K.FiniteIndex] [Group.FG K] (C : Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g ∈ K, (matrixConjugateHom R ρ C g).val.IsUpperTriangular)
    (horder : ∀ g ∈ K, ∀ j, IsOfFinOrder ((matrixConjugateHom R ρ C g).val j j)) :
    ∃ L : Subgroup G, L ≤ K ∧ L.FiniteIndex ∧ HasUnipotentMatrixFlag R ρ L := by
  obtain ⟨L, hle, hindex, hflag⟩ :=
    exists_finiteIndex_unipotent_flag_of_triangular R _ K htri horder
  exact ⟨L, hle, hindex, (hasUnipotentMatrixFlag_matrixConjugateHom_iff R ρ L C).mp hflag⟩

/-- The original group becomes VN from the actual abelian quotient and
finite-order triangular diagonals; scalar triangularizing coordinates may
be arbitrary, without integral or rational descent. -/
theorem isVirtuallyNilpotent_of_scalar_triangular_finiteOrder
    (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (A K : Subgroup G) [A.Normal] [IsMulCommutative A] [K.FiniteIndex] [Group.FG K]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val.IsUpperTriangular)
    (horder : ∀ g ∈ K, ∀ j,
      IsOfFinOrder ((matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val j j)) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨L, _, hindex, hflag⟩ :=
    exists_finiteIndex_flag_of_conjugate_triangular R _ K C htri horder
  have := hindex
  exact isVirtuallyNilpotent_of_scalar_unipotent_flag R A L b hQuot hflag

/-- Under an actual triangularization on a finite-index acting subgroup,
the retained original non-VN condition forces an actual diagonal entry
which is not a root of unity. This is not yet an expansion theorem. -/
theorem nonVN_exists_infiniteOrder_triangular_diagonal
    (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (A K : Subgroup G) [A.Normal] [IsMulCommutative A] [K.FiniteIndex] [Group.FG K]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val.IsUpperTriangular) :
    ∃ g ∈ K, ∃ j, ¬ IsOfFinOrder
      ((matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val j j) := by
  by_contra h
  push Not at h
  exact hnon (isVirtuallyNilpotent_of_scalar_triangular_finiteOrder R A K b hQuot C htri h)

/-- It suffices to find the infinite-order diagonal on any prescribed
finite generating set of the actual finite-index acting subgroup. -/
theorem nonVN_generator_has_infiniteOrder_triangular_diagonal
    (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (A K : Subgroup G) [A.Normal] [IsMulCommutative A] [K.FiniteIndex]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val.IsUpperTriangular)
    (S : Finset K) (hgen : Subgroup.closure (S : Set K) = ⊤) :
    ∃ g ∈ S, ∃ j, ¬ IsOfFinOrder
      ((matrixConjugateHom R (scalarIntegralConjugation R A b) C g.val).val j j) := by
  by_contra h
  push Not at h
  have : Group.FG K := ⟨S, hgen⟩
  let σ := (matrixConjugateHom R (scalarIntegralConjugation R A b) C).comp K.subtype
  have htriK : ∀ g : K, (σ g).val.IsUpperTriangular := fun g => htri g g.property
  have horder := triangular_diagonal_finiteOrder_of_generators R σ htriK S hgen h
  apply hnon (isVirtuallyNilpotent_of_scalar_triangular_finiteOrder R A K b hQuot C htri ?_)
  intro g hg j
  exact horder ⟨g, hg⟩ j

/-- Polycyclicity supplies finite generation of every actual acting subgroup,
so the original-input reduction needs no additional finite-generation premise. -/
theorem IsPolycyclic.nonVN_exists_infiniteOrder_triangular_diagonal
    (hpoly : IsPolycyclic G) (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    (A K : Subgroup G) [A.Normal] [IsMulCommutative A] [K.FiniteIndex]
    (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) R)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val.IsUpperTriangular) :
    ∃ g ∈ K, ∃ j, ¬ IsOfFinOrder
      ((matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val j j) := by
  have : Group.FG K := (IsPolycyclic.of_injective K.subtype Subtype.val_injective hpoly).fg
  exact Vtlean.Finitary.nonVN_exists_infiniteOrder_triangular_diagonal R A K b hnon hQuot C htri

/-- The actual selected integral action has this infinite-order alternative
on every finite-index subgroup and every scalar triangularizing basis.
The existence of such a triangularization remains a separate input. -/
theorem IsJustNonVirtuallyNilpotent.exists_integral_action_triangular_alternative
    (h : IsJustNonVirtuallyNilpotent G) (hpoly : IsPolycyclic G)
    (R : Type*) [CommRing R] [CharZero R] :
    ∃ (A : Subgroup G) (_hA : A.Normal) (_hComm : IsMulCommutative A),
      Infinite A ∧ Group.FG A ∧ IsMulTorsionFree A ∧ Group.IsVirtuallyNilpotent (G ⧸ A) ∧
      ∃ (n : ℕ) (_ : 0 < n) (b : Module.Basis (Fin n) ℤ (Additive A)),
        Infinite (integralConjugation A b).range ∧
        IsPolycyclic (integralConjugation A b).range ∧
        Group.IsVirtuallyNilpotent (integralConjugation A b).range ∧
        ∀ (K : Subgroup G) [K.FiniteIndex] (C : Matrix.GeneralLinearGroup (Fin n) R),
          (∀ g ∈ K, (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val.IsUpperTriangular) →
          ∃ g ∈ K, ∃ j, ¬ IsOfFinOrder
            ((matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val j j) := by
  obtain ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPC, hVN⟩ :=
    h.exists_integral_matrix_action_reduction hpoly
  have := hA
  have := hComm
  refine ⟨A, hA, hComm, hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPC, hVN, ?_⟩
  intro K hK C htri
  exact hpoly.nonVN_exists_infiniteOrder_triangular_diagonal R A K b h.1 hQuot C htri

/-- The same conditional triangular alternative is connected to the full
original VP-but-non-VN input, retaining the actual normal core and quotient. -/
theorem exists_virtuallyPolycyclic_nonVN_triangular_alternative
    (hpoly : IsVirtuallyPolycyclic G) (hG : ¬ Group.IsVirtuallyNilpotent G)
    (R : Type*) [CommRing R] [CharZero R] :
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
            ∀ (K : Subgroup (P ⧸ M)) [K.FiniteIndex] (C : Matrix.GeneralLinearGroup (Fin n) R),
              (∀ g ∈ K, (matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val.IsUpperTriangular) →
              ∃ g ∈ K, ∃ j, ¬ IsOfFinOrder
                ((matrixConjugateHom R (scalarIntegralConjugation R A b) C g).val j j) := by
  obtain ⟨P, hP, hindex, hPC, hnon⟩ := hpoly.exists_nonVN_normal_core hG
  obtain ⟨M, hM, hPCQ, hQ⟩ := exists_polycyclic_justNonVirtuallyNilpotent_quotient hPC hnon
  exact ⟨P, hP, hindex, hPC, M, hM, hPCQ, hQ,
    hQ.exists_integral_action_triangular_alternative hPCQ R⟩

end Vtlean.Finitary
