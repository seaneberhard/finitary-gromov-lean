import Vtlean.Finitary.ExpandingConjugationGrowth

/-! # The full original VP input and the remaining triangularization boundary -/

namespace Vtlean.Finitary

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- The actual selected core, quotient and integral action now have a checked
growth alternative in the original group. Only an actual finite-index scalar
triangularization is still supplied to the selected action; no expansion,
affine action, word witness or group splitting is supplied. -/
theorem exists_virtuallyPolycyclic_nonVN_binary_growth_alternative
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
              ∃ a b : G, BinaryWordsInjective a b := by
  obtain ⟨P, hP, hindex, hPC, M, hM, hPCQ, hQ, A, hA, hComm,
    hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPCImage, hVNImage, halt⟩ :=
    exists_virtuallyPolycyclic_nonVN_expanding_alternative hpoly hG
  have := hM
  have := hA
  have := hComm
  refine ⟨P, hP, hindex, hPC, M, hM, hPCQ, hQ, A, hA, hComm,
    hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPCImage, hVNImage, ?_⟩
  intro K hK C htri
  obtain ⟨g, _, ν, hν, _, _, heigen⟩ := halt K C htri
  obtain ⟨a, d, hfree⟩ :=
    exists_binaryWordsInjective_of_expanding_conjugation_eigenvalue A b g ν hν heigen
  obtain ⟨a', d', hfree'⟩ := exists_binaryWordsInjective_of_surjective
    (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M) hfree
  exact ⟨(a' : G), (d' : G), hfree'.map P.subtype Subtype.val_injective⟩

variable [DecidableEq G]

/-- For the original VP-but-non-VN input, the same actual selected action
has a conditional exponential-growth consequence in the literal original
metric, for every finite generating set. Actual triangularization remains
explicitly required; this is not the unconditional Wolf endpoint. -/
theorem exists_virtuallyPolycyclic_nonVN_exponential_growth_alternative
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
              ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
                ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
                  Real.exp (c * R) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  obtain ⟨P, hP, hindex, hPC, M, hM, hPCQ, hQ, A, hA, hComm,
    hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPCImage, hVNImage, halt⟩ :=
    exists_virtuallyPolycyclic_nonVN_binary_growth_alternative hpoly hG
  have := hM
  have := hA
  have := hComm
  refine ⟨P, hP, hindex, hPC, M, hM, hPCQ, hQ, A, hA, hComm,
    hInfinite, hFG, hFree, hQuot, n, hn, b, hImage, hPCImage, hVNImage, ?_⟩
  intro K hK C htri S hgen
  obtain ⟨a, d, hfree⟩ := halt K C htri
  exact exists_exponential_manuscript_growth_of_binaryWords S hgen hfree

end Vtlean.Finitary
