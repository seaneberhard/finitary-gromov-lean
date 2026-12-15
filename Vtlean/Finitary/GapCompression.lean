import Vtlean.Finitary.SpectralGap

/-!
# Retained energy for the projection with a quantitative gap

The threshold, eigenbasis, and projection are chosen together. The energy
estimate is applied to that same projection, preserving the data for movement.
-/

namespace Vtlean.Finitary

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The finite containing space used for an actual second moment and operator. -/
noncomputable def secondMomentCompressionSpace (A : E →L[ℝ] E) (p : PMF Ω) (f : Ω → E) :
    Submodule ℝ E := LinearMap.range A.toLinearMap ⊔ Submodule.span ℝ (f '' p.support)

omit [CompleteSpace E] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- Finite rank and finite support make the actual containing space finite. -/
theorem secondMomentCompressionSpace_finite (A : E →L[ℝ] E)
    (hA : FiniteDimensional ℝ (LinearMap.range A.toLinearMap))
    (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) :
    FiniteDimensional ℝ (secondMomentCompressionSpace A p f) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (f '' p.support)) :=
    Module.Finite.span_of_finite ℝ (hp.image f)
  unfold secondMomentCompressionSpace
  infer_instance

omit [CompleteSpace E] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem range_le_secondMomentCompressionSpace (A : E →L[ℝ] E) (p : PMF Ω) (f : Ω → E) :
    LinearMap.range A.toLinearMap ≤ secondMomentCompressionSpace A p f := le_sup_left

omit [CompleteSpace E] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem support_mem_secondMomentCompressionSpace (A : E →L[ℝ] E) (p : PMF Ω) (f : Ω → E)
    (x : Ω) (hx : x ∈ p.support) : f x ∈ secondMomentCompressionSpace A p f :=
  (show Submodule.span ℝ (f '' p.support) ≤ secondMomentCompressionSpace A p f from le_sup_right)
    (Submodule.subset_span ⟨x, hx, rfl⟩)

/-- A quadratic comparison on a subspace containing the actual support gives
 the corresponding trace comparison for the actual second moment. -/
theorem secondMoment_trace_le_of_quadratic_on_subspace (W : Submodule ℝ E)
    (L R : E →L[ℝ] E) (c : ℝ) (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E)
    (hfW : ∀ x ∈ p.support, f x ∈ W)
    (hdom : ∀ x : W, ⟪L x, (x : E)⟫_ℝ ≤ c * ⟪R x, (x : E)⟫_ℝ) :
    finiteRankTrace (L * pmfSecondMoment p f) ≤ c * finiteRankTrace (R * pmfSecondMoment p f) := by
  rw [finiteRankTrace_mul_secondMoment_general _ p hp,
    finiteRankTrace_mul_secondMoment_general _ p hp, ← integral_const_mul]
  rw [PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp),
    PMF.integral_eq_sum_of_support_subset (s := hp.toFinset) (by simp)]
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  simpa only [real_inner_comm] using hdom ⟨f x, hfW x (hp.mem_toFinset.mp hx)⟩

/-- The gapped projection satisfies the compression dimension and mass bounds.
The finite containing space may be any one containing the range and support. -/
theorem exists_gap_compression_on_subspace (A : E →L[ℝ] E) (hA : A.IsPositive)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hAW : LinearMap.range A.toLinearMap ≤ W) (htrace : finiteRankTrace A = 1)
    (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E) (hfW : ∀ x ∈ p.support, f x ∈ W)
    {θ η : ℝ} (hθ : 0 < θ) (hη : 1 ≤ η) (hsmall : θ * η ≤ 1 / 1000)
    (hrank : finiteRankTrace (positiveResolvent A θ * pmfSecondMoment p f) ≤ 14 * η) :
    let a := 1 / (1000 * η)
    ∃ t ∈ Set.Icc a (2 * a), ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W,
      ∃ μ : Fin (Module.finrank ℝ W) → ℝ,
      (∀ j, A (b j) = μ j • (b j : E)) ∧ (∀ j, 0 ≤ μ j) ∧
      a ^ 2 / 8 ≤ |t| ∧ (∀ j, a ^ 2 / 8 ≤ |t - μ j|) ∧
      ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
        U ≤ W ∧ A * U.starProjection = U.starProjection * A ∧
        (Module.finrank ℝ U : ℝ) ≤ 1000 * η ∧
        (∀ j, U.starProjection (b j : E) = if t ≤ μ j then (b j : E) else 0) ∧
        finiteRankTrace ((1 - U.starProjection) * pmfSecondMoment p f) ≤ 1 / 10 := by
  let a := 1 / (1000 * η)
  have hηpos : 0 < η := by linarith
  have hη' : 0 < 1000 * η := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; rw [div_le_iff₀ hη']; linarith
  obtain ⟨t, ht, b, μ, he, hμ, hz, hgap, U, hU, hUW, hcomm, hdim, hQ, hdom⟩ :=
    exists_gap_spectral_projection A hA W hAW htrace ha ha1 hθ
  have htpos : 0 < t := ha.trans_le ht.1
  have haη : a * (1000 * η) = 1 := by dsimp [a]; exact one_div_mul_cancel hη'.ne'
  have hlo := mul_le_mul_of_nonneg_right ht.1 hη'.le
  have hhi := mul_le_mul_of_nonneg_right ht.2 hη'.le
  have hmass := secondMoment_trace_le_of_quadratic_on_subspace W (1 - U.starProjection)
    (positiveResolvent A θ) (t + θ) p hp f hfW hdom
  refine ⟨t, ht, b, μ, he, hμ, hz, hgap, U, hU, hUW, hcomm, ?_, hQ, ?_⟩
  · apply hdim.trans
    rw [div_le_iff₀ htpos]
    nlinarith
  · have hb := mul_le_mul_of_nonneg_left hrank (show 0 ≤ t + θ by positivity)
    have hc : (t + θ) * (14 * η) ≤ (1 / 10 : ℝ) := by nlinarith
    exact hmass.trans (hb.trans hc)

/-- The containing space, gapped threshold, and energy-retaining projection are
all constructed from the actual finite-rank operator and finite-support law. -/
theorem exists_secondMoment_gap_compression (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hfinite : FiniteDimensional ℝ (LinearMap.range A.toLinearMap)) (htrace : finiteRankTrace A = 1)
    (p : PMF Ω) (hp : p.support.Finite) (f : Ω → E)
    {θ η : ℝ} (hθ : 0 < θ) (hη : 1 ≤ η) (hsmall : θ * η ≤ 1 / 1000)
    (hrank : finiteRankTrace (positiveResolvent A θ * pmfSecondMoment p f) ≤ 14 * η) :
    let W := secondMomentCompressionSpace A p f
    ∃ _ : FiniteDimensional ℝ W,
    let a := 1 / (1000 * η)
    ∃ t ∈ Set.Icc a (2 * a), ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W,
      ∃ μ : Fin (Module.finrank ℝ W) → ℝ,
      (∀ j, A (b j) = μ j • (b j : E)) ∧ (∀ j, 0 ≤ μ j) ∧
      a ^ 2 / 8 ≤ |t| ∧ (∀ j, a ^ 2 / 8 ≤ |t - μ j|) ∧
      ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
        U ≤ W ∧ A * U.starProjection = U.starProjection * A ∧
        (Module.finrank ℝ U : ℝ) ≤ 1000 * η ∧
        (∀ j, U.starProjection (b j : E) = if t ≤ μ j then (b j : E) else 0) ∧
        finiteRankTrace ((1 - U.starProjection) * pmfSecondMoment p f) ≤ 1 / 10 := by
  have hW := secondMomentCompressionSpace_finite A hfinite p hp f
  refine ⟨hW, ?_⟩
  exact exists_gap_compression_on_subspace A hA (secondMomentCompressionSpace A p f)
    (range_le_secondMomentCompressionSpace A p f) htrace p hp f
    (support_mem_secondMomentCompressionSpace A p f) hθ hη hsmall hrank

end Vtlean.Finitary
