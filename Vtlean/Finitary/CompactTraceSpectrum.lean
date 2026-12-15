import Vtlean.Finitary.GeometricTrace
import Vtlean.Finitary.SpectralGap
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Spectral windows for compact operators with bounded compression traces

Finite-compression bounds control the large eigenvalues without assuming that
the operator has finite rank. Compactness then transfers the gap to its spectrum.
-/

namespace Vtlean.Finitary

open InnerProductSpace Module.End
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem exists_unit_eigenvector (A : E →L[ℝ] E) {μ : ℝ}
    (hμ : HasEigenvalue A.toLinearMap μ) :
    ∃ v : E, ‖v‖ = 1 ∧ A v = μ • v := by
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have he : A v = μ • v := mem_eigenspace_iff.mp hv
  refine ⟨NormedSpace.normalize v, NormedSpace.norm_normalize hv0, ?_⟩
  simp only [NormedSpace.normalize, map_smul, he, smul_smul]
  rw [mul_comm]

omit [CompleteSpace E] in
/-- An orthonormal family captures exactly the sum of its eigenvalues. -/
theorem sum_eigenvalues_le_compression_bound {ι : Type*} [Fintype ι]
    (A : E →L[ℝ] E) (v : ι → E) (hv : Orthonormal ℝ v) (μ : ι → ℝ)
    (he : ∀ i, A (v i) = μ i • v i)
    (htrace : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], projectionTrace U A ≤ 1) :
    ∑ i, μ i ≤ 1 := by
  classical
  let U := Submodule.span ℝ ((Finset.univ.image v : Finset E) : Set E)
  have : FiniteDimensional ℝ U := Module.Finite.span_of_finite ℝ (Finset.finite_toSet _)
  let b := OrthonormalBasis.span hv Finset.univ
  have h := htrace U
  rw [projectionTrace_eq_trace, starProjection_trace_eq_coordinateEnergy_general U b] at h
  have hb (i : (Finset.univ : Finset ι)) : (b i : E) = v i :=
    OrthonormalBasis.span_apply hv Finset.univ i
  simp only [coordinateEnergy, hb, he, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hv.norm_eq_one, one_pow, mul_one] at h
  simpa only [Finset.sum_coe_sort] using h

omit [CompleteSpace E] in
/-- Distinct eigenvalues may be counted by choosing one unit eigenvector each. -/
theorem card_eigenvalues_mul_le_compression_bound (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (htrace : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], projectionTrace U A ≤ 1)
    (T : Finset ℝ) {a : ℝ} (hT : ∀ μ ∈ T, a ≤ μ ∧ HasEigenvalue A.toLinearMap μ) :
    (T.card : ℝ) * a ≤ 1 := by
  classical
  have hex (μ : T) : ∃ v : E, ‖v‖ = 1 ∧ A v = (μ : ℝ) • v :=
    exists_unit_eigenvector A (hT μ μ.property).2
  choose v hn he using hex
  have hv : Orthonormal ℝ v := by
    refine ⟨hn, ?_⟩
    intro i j hij
    have hs : ⟪A (v i), v j⟫_ℝ = ⟪v i, A (v j)⟫_ℝ := hA (v i) (v j)
    rw [he i, he j, real_inner_smul_left, real_inner_smul_right] at hs
    have hij' : (i : ℝ) ≠ (j : ℝ) := fun h => hij (Subtype.ext h)
    exact (mul_eq_zero.mp (by nlinarith [hs] :
      ((i : ℝ) - (j : ℝ)) * ⟪v i, v j⟫_ℝ = 0)).resolve_left (sub_ne_zero.mpr hij')
  have hsum := sum_eigenvalues_le_compression_bound A v hv (fun μ : T => (μ : ℝ)) he htrace
  calc
    (T.card : ℝ) * a = ∑ _μ : T, a := by simp
    _ ≤ ∑ μ : T, (μ : ℝ) := Finset.sum_le_sum fun μ _ => (hT μ μ.property).1
    _ ≤ 1 := hsum

omit [CompleteSpace E] in
/-- Positive thresholds contain only finitely many distinct eigenvalues. -/
theorem finite_large_eigenvalues_of_compression_bound (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (htrace : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], projectionTrace U A ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    {μ : ℝ | a ≤ μ ∧ HasEigenvalue A.toLinearMap μ}.Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / a)
  obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have h := card_eigenvalues_mul_le_compression_bound A hA htrace T (fun μ hμ => hT hμ)
  rw [hcard] at h
  exact (not_lt_of_ge h) ((div_lt_iff₀ ha).mp hn)

/-- A gap in the manuscript's window, for the whole spectrum of a compact operator. -/
theorem exists_compact_compression_gap (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (hcompact : IsCompactOperator A)
    (htrace : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], projectionTrace U A ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ h ∈ Set.Icc (lam / 2) (3 * lam / 4),
      lam ^ 2 / 64 ≤ |h| ∧ ∀ μ ∈ spectrum ℝ A, lam ^ 2 / 64 ≤ |h - μ| := by
  classical
  let F := {μ : ℝ | lam / 4 ≤ μ ∧ HasEigenvalue A.toLinearMap μ}
  have hF : F.Finite := finite_large_eigenvalues_of_compression_bound A hA htrace (by positivity)
  let T := hF.toFinset
  have hc : (T.card : ℝ) * (lam / 4) ≤ 1 :=
    card_eigenvalues_mul_le_compression_bound A hA htrace T (fun μ hμ => hF.mem_toFinset.mp hμ)
  have hmul := mul_le_mul_of_nonneg_right hc hlam.le
  have hlen : (T.card : ℝ) * (2 * (lam ^ 2 / 64)) < 3 * lam / 4 - lam / 2 := by
    nlinarith
  obtain ⟨h, hh, hgap⟩ := exists_interval_point_away T (fun x => x) (by positivity) hlen
  have hlam2 : lam ^ 2 ≤ lam := by nlinarith
  refine ⟨h, hh, ?_, ?_⟩
  · rw [abs_of_pos (by linarith [hh.1] : 0 < h)]
    nlinarith [hh.1]
  · intro μ hμ
    by_cases hμlo : lam / 4 ≤ μ
    · have hμ0 : μ ≠ 0 := by linarith
      have he := (hcompact.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ
      exact hgap μ (hF.mem_toFinset.mpr ⟨hμlo, he⟩)
    · rw [abs_of_pos (by linarith [hh.1] : 0 < h - μ)]
      nlinarith [hh.1]

/-- A nonzero positive compact operator attains its norm at an eigenvector. -/
theorem positive_compact_hasEigenvalue_norm (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hcompact : IsCompactOperator A) (h0 : 0 < ‖A‖) :
    HasEigenvalue A.toLinearMap ‖A‖ := by
  have hAn : A ≠ 0 := norm_pos_iff.mp h0
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp (by
    intro hE
    have : A = 0 := ContinuousLinearMap.ext (fun x => Subsingleton.elim _ _)
    exact hAn this)
  apply (hcompact.hasEigenvalue_iff_mem_spectrum h0.ne').mpr
  by_contra hn
  have hr : algebraMap ℝ ℝ ‖A‖ ∈ resolventSet ℝ A := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, spectrum, Set.mem_compl_iff,
      not_not] using hn
  obtain ⟨ε, hε, he⟩ := A.rayleighQuotient_le_of_norm_mem_resolventSet hr
  have hnonneg (x : E) : 0 ≤ A.rayleighQuotient x := by
    exact div_nonneg (hA.re_inner_nonneg_left x) (sq_nonneg ‖x‖)
  have hb (x : E) : |A.rayleighQuotient x| ≤ ‖A‖ - ε := by
    rw [abs_of_nonneg (hnonneg x)]
    exact he x
  have h := ciSup_le hb
  rw [← A.norm_eq_iSup_rayleighQuotient hA.isSymmetric] at h
  linarith

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The gap is selected from the actual geometric covariance spectrum. -/
theorem geometricWalkEnergy_exists_spectral_gap
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 ≤ t) :
    let A := geometricWalkEnergy ρ S hS k t
    ∃ h ∈ Set.Icc (‖A‖ / 2) (3 * ‖A‖ / 4),
      ‖A‖ ^ 2 / 64 ≤ |h| ∧ ∀ μ ∈ spectrum ℝ A, ‖A‖ ^ 2 / 64 ≤ |h - μ| := by
  apply exists_compact_compression_gap _ (geometricWalkEnergy_positive ρ S hS k ht).isSymmetric
    (geometricWalkEnergy_compact ρ S hS k ht)
    (fun U _ => (geometricWalkEnergy_projectionTrace_bounds ρ S hS k henergy U ht).2)
    (geometricWalkEnergy_norm_pos ρ S hS k henergy ht)
    (geometricWalkEnergy_norm_le_one ρ S hS k henergy ht)

end Vtlean.Finitary
