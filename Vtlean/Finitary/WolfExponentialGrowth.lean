import Vtlean.Finitary.NilpotentMatrixTriangularization
import Vtlean.Finitary.VirtuallyPolycyclicTriangularGrowth
import Vtlean.Finitary.ExponentialLogPowerGrowth

/-! # Genuine Wolf growth from the original virtually polycyclic non-VN input -/

namespace Vtlean.Finitary

open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- The original VP-but-non-VN group has an actual binary pair. The selected
integral action is triangularized internally; no linear or growth witness is assumed. -/
theorem wolf_exists_binaryWordsInjective (hpoly : IsVirtuallyPolycyclic G)
    (hnon : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ a b : G, BinaryWordsInjective a b := by
  obtain ⟨P, _, _, _, M, hM, _, _, A, hA, hComm, _, _, _, _,
    n, _, b, _, _, hVNimage, halt⟩ :=
    exists_virtuallyPolycyclic_nonVN_binary_growth_alternative hpoly hnon
  have := hM
  have := hA
  have := hComm
  obtain ⟨K, _, hKindex, C, htri⟩ := integral_vn_image_exists_triangularization A b hVNimage
  have := hKindex
  exact halt K C htri

/-- Wolf's exponential growth in the original literal real-radius word metric,
for every actual finite generating set. -/
theorem wolf_exponential_manuscript_growth (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hpoly : IsVirtuallyPolycyclic G) (hnon : ¬ Group.IsVirtuallyNilpotent G) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      Real.exp (c * R) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  obtain ⟨a, b, hfree⟩ := wolf_exists_binaryWordsInjective hpoly hnon
  exact exists_exponential_manuscript_growth_of_binaryWords S hgen hfree

/-- The same original input implies every real logarithmic-power growth bound
at every radius at least e, with constants depending on the group and generators. -/
theorem wolf_manuscript_logPower_growth (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hpoly : IsVirtuallyPolycyclic G) (hnon : ¬ Group.IsVirtuallyNilpotent G) (p : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, Real.exp 1 ≤ R →
      Real.exp (c * (Real.log R) ^ p) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  obtain ⟨a, b, hfree⟩ := wolf_exists_binaryWordsInjective hpoly hnon
  exact exists_manuscript_logPower_growth_of_binaryWords S hgen hfree p

/-- Nonnegative logarithmic powers have the original radius-one interface. -/
theorem wolf_manuscript_nonnegative_logPower_growth (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hpoly : IsVirtuallyPolycyclic G) (hnon : ¬ Group.IsVirtuallyNilpotent G)
    {p : ℝ} (hp : 0 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R →
      Real.exp (c * (Real.log R) ^ p) ≤ ((manuscriptWordBall S R).card : ℝ) := by
  classical
  obtain ⟨a, b, hfree⟩ := wolf_exists_binaryWordsInjective hpoly hnon
  exact exists_manuscript_nonnegative_logPower_growth_of_binaryWords S hgen hfree hp

end Vtlean.Finitary
