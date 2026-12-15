import Vtlean.Finitary.CyclicCharacterAffineAction
import Vtlean.Finitary.BinaryWordRealGrowth

/-! # Actual group growth from expanding integral conjugation -/

namespace Vtlean.Finitary

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- An expanding eigenvalue of the actual integral conjugation action gives
an actual binary pair. The scalar functional and nonzero lattice vector are
constructed from the eigenvalue internally. -/
theorem exists_binaryWordsInjective_of_expanding_conjugation_eigenvalue
    {n : ℕ} (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (g : G) (ν : ℂ) (hν : 1 < ‖ν‖)
    (heigen : Module.End.HasEigenvalue (scalarIntegralConjugation ℂ A b g).val.mulVecLin ν) :
    ∃ a b : G, BinaryWordsInjective a b := by
  obtain ⟨ψ, i, hi, hψ⟩ := exists_integral_conjugation_eigenfunctional A b g ν heigen
  exact exists_binaryWordsInjective_of_expanding_lattice_character A g ψ ν hν hψ (b i) hi

/-- The retained original non-VN condition, actual VN quotient and actual
finite-index scalar triangularization now supply an actual binary pair. -/
theorem nonVN_exists_binaryWordsInjective_of_triangular
    {n : ℕ} (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    [K.FiniteIndex] [Group.FG K] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular) :
    ∃ a b : G, BinaryWordsInjective a b := by
  obtain ⟨g, _, ν, hν, _, _, heigen⟩ :=
    nonVN_exists_expanding_eigenvalue_of_triangular A K b hnon hQuot C htri
  exact exists_binaryWordsInjective_of_expanding_conjugation_eigenvalue A b g ν hν heigen

/-- Polycyclicity supplies the actual subgroup finite-generation input. -/
theorem IsPolycyclic.nonVN_exists_binaryWordsInjective_of_triangular
    (hpoly : IsPolycyclic G) {n : ℕ} (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    [K.FiniteIndex] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular) :
    ∃ a b : G, BinaryWordsInjective a b := by
  have : Group.FG K := (IsPolycyclic.of_injective K.subtype Subtype.val_injective hpoly).fg
  exact Vtlean.Finitary.nonVN_exists_binaryWordsInjective_of_triangular A K b hnon hQuot C htri

variable [DecidableEq G]

/-- Literal real-radius manuscript growth follows from the derived expanding
character for every actual finite generating set. Both constants are constructed. -/
theorem exists_exponential_manuscript_growth_of_expanding_lattice_character
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] (g : G)
    (ψ : Additive A →ₗ[ℤ] ℂ) (ν : ℂ) (hν : 1 < ‖ν‖)
    (hψ : ∀ x, ψ (abelianConjugationLinear A g x) = ν * ψ x)
    (x : Additive A) (hx : ψ x ≠ 0)
    (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp (c * R) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  obtain ⟨a, b, hfree⟩ := exists_binaryWordsInjective_of_expanding_lattice_character A g ψ ν hν hψ x hx
  exact exists_exponential_manuscript_growth_of_binaryWords S hgen hfree

/-- An actual expanding conjugation eigenvalue suffices for actual exponential
growth, without a separately supplied affine action or word-freeness input. -/
theorem exists_exponential_manuscript_growth_of_expanding_conjugation_eigenvalue
    {n : ℕ} (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (b : Module.Basis (Fin n) ℤ (Additive A)) (g : G) (ν : ℂ) (hν : 1 < ‖ν‖)
    (heigen : Module.End.HasEigenvalue (scalarIntegralConjugation ℂ A b g).val.mulVecLin ν)
    (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp (c * R) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  obtain ⟨a, b, hfree⟩ := exists_binaryWordsInjective_of_expanding_conjugation_eigenvalue A b g ν hν heigen
  exact exists_exponential_manuscript_growth_of_binaryWords S hgen hfree

/-- All spectral and geometric steps after a supplied actual finite-index
triangularization are now checked for the original group and metric. -/
theorem nonVN_exists_exponential_manuscript_growth_of_triangular
    {n : ℕ} (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    [K.FiniteIndex] [Group.FG K] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular)
    (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp (c * R) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  obtain ⟨a, b, hfree⟩ := nonVN_exists_binaryWordsInjective_of_triangular A K b hnon hQuot C htri
  exact exists_exponential_manuscript_growth_of_binaryWords S hgen hfree

/-- In a polycyclic group no finite-generation assumption on the supplied
actual finite-index triangular acting subgroup is necessary. -/
theorem IsPolycyclic.nonVN_exists_exponential_manuscript_growth_of_triangular
    (hpoly : IsPolycyclic G) {n : ℕ} (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    [K.FiniteIndex] (b : Module.Basis (Fin n) ℤ (Additive A))
    (hnon : ¬ Group.IsVirtuallyNilpotent G) (hQuot : Group.IsVirtuallyNilpotent (G ⧸ A))
    (C : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (htri : ∀ g ∈ K,
      (matrixConjugateHom ℂ (scalarIntegralConjugation ℂ A b) C g).val.IsUpperTriangular)
    (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp (c * R) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  obtain ⟨a, b, hfree⟩ := hpoly.nonVN_exists_binaryWordsInjective_of_triangular A K b hnon hQuot C htri
  exact exists_exponential_manuscript_growth_of_binaryWords S hgen hfree

end Vtlean.Finitary
