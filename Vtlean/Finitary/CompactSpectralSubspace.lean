import Vtlean.Finitary.CompactTraceSpectrum

/-! # Actual finite-dimensional high spectral subspaces

The space is the sum of all eigenspaces at or above a positive threshold.
Its finiteness follows from the proved compression-trace bound and compactness.
-/

namespace Vtlean.Finitary

open InnerProductSpace Module.End
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual high eigenspace sum, with no finite-rank assumption on `A`. -/
noncomputable def compactHighSpace (A : E →L[ℝ] E) (a : ℝ) : Submodule ℝ E :=
  ⨆ μ : {μ : ℝ // a ≤ μ ∧ HasEigenvalue A.toLinearMap μ}, eigenspace A.toLinearMap (μ : ℝ)

omit [CompleteSpace E] in
theorem eigenspace_le_compactHighSpace (A : E →L[ℝ] E) (a : ℝ) {μ : ℝ}
    (hμ : a ≤ μ) (he : HasEigenvalue A.toLinearMap μ) :
    eigenspace A.toLinearMap μ ≤ compactHighSpace A a :=
  le_iSup (fun ν : {ν : ℝ // a ≤ ν ∧ HasEigenvalue A.toLinearMap ν} =>
    eigenspace A.toLinearMap (ν : ℝ)) ⟨μ, hμ, he⟩

theorem compactHighSpace_finiteDimensional (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (hcompact : IsCompactOperator A)
    (htrace : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], projectionTrace U A ≤ 1)
    {a : ℝ} (ha : 0 < a) : FiniteDimensional ℝ (compactHighSpace A a) := by
  let F := {μ : ℝ // a ≤ μ ∧ HasEigenvalue A.toLinearMap μ}
  have : Finite F := (finite_large_eigenvalues_of_compression_bound A hA htrace ha).to_subtype
  have : ∀ μ : F, FiniteDimensional ℝ (eigenspace A.toLinearMap (μ : ℝ)) :=
    fun μ => ContinuousLinearMap.finite_dimensional_eigenspace hcompact μ
      (ne_of_gt (ha.trans_le μ.property.1))
  exact Submodule.finiteDimensional_iSup _

omit [CompleteSpace E] in
theorem compactHighSpace_invariant (A : E →L[ℝ] E) (a : ℝ) :
    ∀ v ∈ compactHighSpace A a, A v ∈ compactHighSpace A a := by
  intro v hv
  refine Submodule.iSup_induction
    (fun μ : {μ : ℝ // a ≤ μ ∧ HasEigenvalue A.toLinearMap μ} =>
      eigenspace A.toLinearMap (μ : ℝ))
    (motive := fun v => A v ∈ compactHighSpace A a) hv ?_ ?_ ?_
  · intro μ v hv
    rw [show A v = (μ : ℝ) • v from mem_eigenspace_iff.mp hv]
    exact (compactHighSpace A a).smul_mem _
      (eigenspace_le_compactHighSpace A a μ.property.1 μ.property.2 hv)
  · simp
  · intro x y hx hy
    rw [map_add]
    exact (compactHighSpace A a).add_mem hx hy

omit [CompleteSpace E] in
/-- Projection acts by the literal threshold rule on every eigenvector. -/
theorem compactHighSpace_projection_eigenvector (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (a : ℝ) [FiniteDimensional ℝ (compactHighSpace A a)] {μ : ℝ} (v : E)
    (he : A v = μ • v) :
    (compactHighSpace A a).starProjection v = if a ≤ μ then v else 0 := by
  classical
  by_cases hμ : a ≤ μ
  · rw [ite_eq_left hμ]
    by_cases hv : v = 0
    · simp [hv]
    · apply Submodule.starProjection_eq_self_iff.mpr
      exact eigenspace_le_compactHighSpace A a hμ
        (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr he, hv⟩)
        (mem_eigenspace_iff.mpr he)
  · rw [ite_eq_right hμ]
    apply ((compactHighSpace A a).starProjection_apply_eq_zero_iff).mpr
    change v ∈ (⨆ ν : {ν : ℝ // a ≤ ν ∧ HasEigenvalue A.toLinearMap ν},
      eigenspace A.toLinearMap (ν : ℝ))ᗮ
    rw [← Submodule.iInf_orthogonal]
    simp only [Submodule.mem_iInf]
    intro ν w hw
    exact hA.orthogonalFamily_eigenspaces (by linarith [ν.property.1] : (ν : ℝ) ≠ μ)
      ⟨w, hw⟩ ⟨v, mem_eigenspace_iff.mpr he⟩

omit [CompleteSpace E] in
/-- Symmetric invariance makes the ambient orthogonal projection commute. -/
theorem compactHighSpace_projection_commute (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (a : ℝ) [FiniteDimensional ℝ (compactHighSpace A a)] :
    A * (compactHighSpace A a).starProjection = (compactHighSpace A a).starProjection * A := by
  let U := compactHighSpace A a
  ext x
  change A (U.starProjection x) = U.starProjection (A x)
  symm
  apply U.eq_starProjection_of_mem_of_inner_eq_zero
  · exact compactHighSpace_invariant A a _ (U.starProjection_apply_mem x)
  · intro w hw
    rw [← map_sub]
    have hs : ⟪A (x - U.starProjection x), w⟫_ℝ =
        ⟪x - U.starProjection x, A w⟫_ℝ := hA _ _
    rw [hs]
    exact U.starProjection_inner_eq_zero x (A w) (compactHighSpace_invariant A a w hw)

omit [CompleteSpace E] in
/-- Every vector in the selected subspace satisfies the threshold quadratic bound. -/
theorem compactHighSpace_quadratic_lower (A : E →L[ℝ] E) (hA : A.IsSymmetric)
    (a : ℝ) [FiniteDimensional ℝ (compactHighSpace A a)] (x : compactHighSpace A a) :
    a * ‖(x : E)‖ ^ 2 ≤ ⟪A x, (x : E)⟫_ℝ := by
  let U := compactHighSpace A a
  let L := A.toLinearMap.restrict (compactHighSpace_invariant A a)
  have hs : L.IsSymmetric := hA.restrict_invariant (compactHighSpace_invariant A a)
  let b := hs.eigenvectorBasis rfl
  let μ := hs.eigenvalues rfl
  have he (i) : A (b i) = μ i • (b i : E) :=
    congrArg (fun y : U => (y : E)) (hs.apply_eigenvectorBasis rfl i)
  have hμ (i) : a ≤ μ i := by
    by_contra hi
    have h := compactHighSpace_projection_eigenvector A hA a (b i) (he i)
    rw [ite_eq_right hi, U.starProjection_mem_subspace_eq_self] at h
    have hn := b.norm_eq_one i
    have hz : ‖b i‖ = 0 := by simpa only [Submodule.norm_coe, norm_zero] using congrArg norm h
    linarith
  rw [inner_diagonal_on_subspace U b A hA μ he x]
  have hn : ∑ i, ⟪(b i : E), (x : E)⟫_ℝ ^ 2 = ‖(x : E)‖ ^ 2 := b.sum_sq_inner_right x
  rw [← hn, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)

/-- A positive threshold at most the norm selects a nonzero subspace. -/
theorem compactHighSpace_ne_bot (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hcompact : IsCompactOperator A) {a : ℝ} (ha : 0 < a) (haA : a ≤ ‖A‖) :
    compactHighSpace A a ≠ ⊥ := by
  obtain ⟨v, hn, he⟩ := exists_unit_eigenvector A
    (positive_compact_hasEigenvalue_norm A hA hcompact (ha.trans_le haA))
  have hv0 : v ≠ 0 := by intro hv; simp [hv] at hn
  have hv : v ∈ compactHighSpace A a :=
    eigenspace_le_compactHighSpace A a haA
      (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr he, hv0⟩)
      (mem_eigenspace_iff.mpr he)
  intro hbot
  exact hv0 (by simpa only [hbot, Submodule.mem_bot] using hv)

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- An actual nonzero spectral projection at a quantitatively separated cutoff.
Retained initial energy and leakage are separate, remaining estimates. -/
theorem geometricWalkEnergy_exists_top_subspace
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 ≤ t) :
    let A := geometricWalkEnergy ρ S hS k t
    ∃ h ∈ Set.Icc (‖A‖ / 2) (3 * ‖A‖ / 4),
      (∀ μ ∈ spectrum ℝ A, ‖A‖ ^ 2 / 64 ≤ |h - μ|) ∧
      ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
        U ≠ ⊥ ∧ A * U.starProjection = U.starProjection * A ∧
        (1 : ℕ) ≤ Module.finrank ℝ U ∧ (Module.finrank ℝ U : ℝ) ≤ 2 / ‖A‖ ∧
        (∀ μ v, A v = μ • v → U.starProjection v = if h ≤ μ then v else 0) ∧
        (∀ v : U, (‖A‖ / 2) * ‖(v : E)‖ ^ 2 ≤ ⟪A v, (v : E)⟫_ℝ) := by
  let A := geometricWalkEnergy ρ S hS k t
  have hp : A.IsPositive := geometricWalkEnergy_positive ρ S hS k ht
  have hc : IsCompactOperator A := geometricWalkEnergy_compact ρ S hS k ht
  have hn : 0 < ‖A‖ := geometricWalkEnergy_norm_pos ρ S hS k henergy ht
  obtain ⟨h, hh, _, hgap⟩ := geometricWalkEnergy_exists_spectral_gap ρ S hS k henergy ht
  have hh0 : 0 < h := by linarith [hh.1]
  let U := compactHighSpace A h
  have : FiniteDimensional ℝ U := compactHighSpace_finiteDimensional A hp.isSymmetric hc
    (fun W _ => (geometricWalkEnergy_projectionTrace_bounds ρ S hS k henergy W ht).2) hh0
  have hU : U ≠ ⊥ := compactHighSpace_ne_bot A hp hc hh0 (by linarith [hh.2])
  have hlo (v : U) : (‖A‖ / 2) * ‖(v : E)‖ ^ 2 ≤ ⟪A v, (v : E)⟫_ℝ :=
    (mul_le_mul_of_nonneg_right hh.1 (sq_nonneg _)).trans
      (compactHighSpace_quadratic_lower A hp.isSymmetric h v)
  refine ⟨h, hh, hgap, U, inferInstance, hU,
    compactHighSpace_projection_commute A hp.isSymmetric h, ?_,
    geometricWalkEnergy_top_rank_bound ρ S hS k henergy U ht hn hlo, ?_, hlo⟩
  · exact Nat.one_le_iff_ne_zero.mpr (fun hz => hU (Submodule.finrank_eq_zero.mp hz))
  · intro μ v he
    exact compactHighSpace_projection_eigenvector A hp.isSymmetric h v he

end Vtlean.Finitary
