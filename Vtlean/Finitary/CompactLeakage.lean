import Vtlean.Finitary.CompactSpectralBounds
import Vtlean.Finitary.ProjectionMovement

/-! # Leakage across a compact spectral cutoff

Only the high subspace is diagonalized. A quadratic upper bound on its
orthogonal complement controls the entire moved-vector remainder, including
infinite-dimensional directions, by the commutator.
-/

namespace Vtlean.Finitary

open InnerProductSpace Module.End
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A quadratic bound on the low space gives a gap estimate for each moved
high eigenvector, without an eigenbasis of the low space. -/
theorem invariant_cutoff_moved_eigenvector_bound (A T : E →L[ℝ] E)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    (hinv : ∀ x ∈ U, A x ∈ U) {a r μ : ℝ} (hr : 0 ≤ r)
    (hlow : ∀ x : Uᗮ, ⟪A x, (x : E)⟫_ℝ ≤ a * ‖(x : E)‖ ^ 2)
    (hgap : r ≤ μ - a) (v : E) (hv : A v = μ • v) :
    r ^ 2 * ‖(1 - U.starProjection) (T v)‖ ^ 2 ≤ ‖(T * A - A * T) v‖ ^ 2 := by
  let y := T v
  let z := y - U.starProjection y
  let c := (T * A - A * T) v
  have hz : z ∈ Uᗮ := U.sub_starProjection_mem_orthogonal y
  have hy : y = z + U.starProjection y := by dsimp [z]; abel
  have hQ : ⟪U.starProjection y, z⟫_ℝ = 0 :=
    U.inner_right_of_mem_orthogonal (U.starProjection_apply_mem y) hz
  have hAQ : ⟪A (U.starProjection y), z⟫_ℝ = 0 :=
    U.inner_right_of_mem_orthogonal (hinv _ (U.starProjection_apply_mem y)) hz
  have hinner : ⟪y, z⟫_ℝ = ‖z‖ ^ 2 := by
    calc ⟪y, z⟫_ℝ = ⟪z + U.starProjection y, z⟫_ℝ := congrArg (fun x => ⟪x, z⟫_ℝ) hy
      _ = _ := by rw [inner_add_left, hQ, add_zero, real_inner_self_eq_norm_sq]
  have hAinner : ⟪A y, z⟫_ℝ = ⟪A z, z⟫_ℝ := by
    calc ⟪A y, z⟫_ℝ = ⟪A (z + U.starProjection y), z⟫_ℝ := congrArg (fun x => ⟪A x, z⟫_ℝ) hy
      _ = _ := by rw [map_add, inner_add_left, hAQ, add_zero]
  have hc : c = μ • y - A y := by simp [c, y, sub_apply, mul_apply_eq_comp, hv]
  have hci : ⟪c, z⟫_ℝ = μ * ‖z‖ ^ 2 - ⟪A z, z⟫_ℝ := by
    rw [hc, inner_sub_left, real_inner_smul_left, hinner, hAinner]
  have hlo := hlow ⟨z, hz⟩
  change ⟪A z, z⟫_ℝ ≤ a * ‖z‖ ^ 2 at hlo
  have hbound : r * ‖z‖ ^ 2 ≤ ‖c‖ * ‖z‖ := by
    have h := real_inner_le_norm c z
    rw [hci] at h
    have hg := mul_le_mul_of_nonneg_right hgap (sq_nonneg ‖z‖)
    nlinarith
  change r ^ 2 * ‖z‖ ^ 2 ≤ ‖c‖ ^ 2
  by_cases hz0 : ‖z‖ = 0
  · simp only [hz0, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sq_nonneg _
  · have hzp : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    have hlin : r * ‖z‖ ≤ ‖c‖ := by nlinarith
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hr (norm_nonneg _)) hlin 2

/-- The actual high space has an orthonormal eigenbasis whose eigenvalues
are at least the cutoff plus its spectral gap. -/
theorem compactHighSpace_exists_gapped_basis (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hc : IsCompactOperator A) {a r : ℝ} (ha : 0 < a)
    [FiniteDimensional ℝ (compactHighSpace A a)]
    (hgap : ∀ μ ∈ spectrum ℝ A, r ≤ |a - μ|) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (compactHighSpace A a))) ℝ
        (compactHighSpace A a), ∃ μ : Fin (Module.finrank ℝ (compactHighSpace A a)) → ℝ,
      (∀ i, A (b i) = μ i • (b i : E)) ∧ (∀ i, r ≤ μ i - a) := by
  let U := compactHighSpace A a
  let L := A.toLinearMap.restrict (compactHighSpace_invariant A a)
  have hs : L.IsSymmetric := hA.isSymmetric.restrict_invariant (compactHighSpace_invariant A a)
  let b := hs.eigenvectorBasis rfl
  let μ := hs.eigenvalues rfl
  have he (i) : A (b i) = μ i • (b i : E) :=
    congrArg (fun y : U => (y : E)) (hs.apply_eigenvectorBasis rfl i)
  refine ⟨b, μ, he, ?_⟩
  intro i
  have hlo := compactHighSpace_quadratic_lower A hA.isSymmetric a (b i)
  rw [he i, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Submodule.norm_coe, b.norm_eq_one, one_pow, mul_one, mul_one] at hlo
  have hn : (b i : E) ≠ 0 := by
    intro h
    have hnorm := b.norm_eq_one i
    have hz : ‖b i‖ = 0 := by simpa only [Submodule.norm_coe, norm_zero] using congrArg norm h
    linarith
  have heig : HasEigenvalue A.toLinearMap (μ i) :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (he i), hn⟩
  have hspec := (hc.hasEigenvalue_iff_mem_spectrum (ne_of_gt (ha.trans_le hlo))).mp heig
  have h := hgap (μ i) hspec
  rwa [abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub] at h

/-- Summing over only the high basis controls the finite-rank leakage operator. -/
theorem compactHighSpace_projectionLeakageSquare_le (A T : E →L[ℝ] E)
    (hA : A.IsPositive) (hc : IsCompactOperator A) {a r C : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    [FiniteDimensional ℝ (compactHighSpace A a)]
    (hgap : ∀ μ ∈ spectrum ℝ A, r ≤ |a - μ|)
    (htest : ∀ v : Fin (Module.finrank ℝ (compactHighSpace A a)) → E,
      Orthonormal ℝ v → ∑ i, ‖(T * A - A * T) (v i)‖ ^ 2 ≤ C) :
    r ^ 2 * projectionLeakageSquare (compactHighSpace A a) T ≤ C := by
  let U := compactHighSpace A a
  obtain ⟨b, μ, he, hμ⟩ := compactHighSpace_exists_gapped_basis A hA hc ha hgap
  have hb : Orthonormal ℝ (fun i => (b i : E)) := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp b.orthonormal i j
  rw [projectionLeakageSquare_eq_sum U U le_rfl b T, Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => ?_)).trans (htest _ hb)
  have h := invariant_cutoff_moved_eigenvector_bound A T U
    (compactHighSpace_invariant A a) hr
    (compactHighSpace_orthogonal_quadratic_upper A hA hc ha.le) (hμ i) (b i) (he i)
  simpa only [projectionLeakage, mul_apply_eq_comp, U.starProjection_mem_subspace_eq_self] using h

/-- The operator norm of leakage obeys the same squared spectral-gap bound. -/
theorem compactHighSpace_projectionLeakage_norm_sq_le (A T : E →L[ℝ] E)
    (hA : A.IsPositive) (hc : IsCompactOperator A) {a r C : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    [FiniteDimensional ℝ (compactHighSpace A a)]
    (hgap : ∀ μ ∈ spectrum ℝ A, r ≤ |a - μ|)
    (htest : ∀ v : Fin (Module.finrank ℝ (compactHighSpace A a)) → E,
      Orthonormal ℝ v → ∑ i, ‖(T * A - A * T) (v i)‖ ^ 2 ≤ C) :
    r ^ 2 * ‖projectionLeakage (compactHighSpace A a) T‖ ^ 2 ≤ C :=
  (mul_le_mul_of_nonneg_left (projectionLeakage_norm_sq_le _ _) (sq_nonneg r)).trans
    (compactHighSpace_projectionLeakageSquare_le A T hA hc ha hr hgap htest)

end Vtlean.Finitary
