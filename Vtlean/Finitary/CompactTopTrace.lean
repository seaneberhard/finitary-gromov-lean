import Vtlean.Finitary.CompactSpectralBounds

/-! # Maximality of the top compression trace and retained generator energy -/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Any conjugated compression is bounded by the cutoff contribution plus
all the trace of the positive finite-rank excess. -/
theorem projectionTrace_conjugation_le_cutoff (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hc : IsCompactOperator A) {a : ℝ} (ha : 0 ≤ a)
    [FiniteDimensional ℝ (compactHighSpace A a)]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (T : E ≃ₗᵢ[ℝ] E) :
    projectionTrace V (operatorConjugation T A) ≤ a * (Module.finrank ℝ V : ℝ) +
      finiteRankTrace (spectralExcess A a (compactHighSpace A a)) := by
  let C := spectralExcess A a (compactHighSpace A a)
  have hC : FiniteDimensional ℝ (LinearMap.range C.toLinearMap) :=
    Submodule.finiteDimensional_of_le (spectralExcess_range_le A a _)
  have hpC : C.IsPositive := spectralExcess_positive A hA.isSymmetric a
  have htr := projectionTrace_le_finiteRankTrace V (operatorConjugation T C)
    (operatorConjugation_finiteDimensional_range T C hC) (operatorConjugation_positive T C hpC)
  rw [finiteRankTrace_conjugation T C hC] at htr
  apply le_trans _ (add_le_add (le_refl (a * (Module.finrank ℝ V : ℝ))) htr)
  let b := stdOrthonormalBasis ℝ V
  have hi (i : Fin (Module.finrank ℝ V)) :
      ⟪operatorConjugation T A (b i), (b i : E)⟫_ℝ ≤
        a + ⟪operatorConjugation T C (b i), (b i : E)⟫_ℝ := by
    rw [operatorConjugation_inner, operatorConjugation_inner]
    have hn : ‖T.symm (b i : E)‖ = 1 := by simp only [T.symm.norm_map, Submodule.norm_coe, b.norm_eq_one]
    simpa only [hn, one_pow, mul_one] using
      spectralExcess_quadratic_upper A hA hc ha (T.symm (b i))
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  simpa only [projectionTrace, coordinateEnergyCLM_apply, coordinateEnergy,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm] using hs

/-- The actual top subspace maximizes the trace among its orthogonal translates. -/
theorem compactHighSpace_conjugation_trace_le (A : E →L[ℝ] E) (hA : A.IsPositive)
    (hc : IsCompactOperator A) {a : ℝ} (ha : 0 ≤ a)
    [FiniteDimensional ℝ (compactHighSpace A a)] (T : E ≃ₗᵢ[ℝ] E) :
    projectionTrace (compactHighSpace A a) (operatorConjugation T A) ≤
      projectionTrace (compactHighSpace A a) A := by
  have h := projectionTrace_conjugation_le_cutoff A hA hc ha (compactHighSpace A a) T
  rw [spectralExcess_trace] at h
  linarith

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- Averaging orthogonal conjugates cannot increase the top compression trace. -/
theorem compactHighSpace_energyAveraging_trace_le
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty)
    (A : E →L[ℝ] E) (hA : A.IsPositive) (hc : IsCompactOperator A)
    {a : ℝ} (ha : 0 ≤ a) [FiniteDimensional ℝ (compactHighSpace A a)] :
    projectionTrace (compactHighSpace A a) (energyAveraging ρ S A) ≤
      projectionTrace (compactHighSpace A a) A := by
  let U := compactHighSpace A a
  have hs : ∑ s ∈ S, projectionTrace U (operatorConjugation (ρ s) A) ≤
      (S.card : ℝ) * projectionTrace U A := by
    calc
      _ ≤ ∑ _s ∈ S, projectionTrace U A := Finset.sum_le_sum
        (fun s _ => compactHighSpace_conjugation_trace_le A hA hc ha (ρ s))
      _ = _ := by simp
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hmul := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg S.card))
  change projectionTrace U (orbitAverage (conjugationRepresentation ρ) S A) ≤ _
  rw [orbitAverage_apply, map_smul, map_sum]
  simpa only [conjugationRepresentation_apply, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul] using hmul

/-- The resolvent identity transfers the retained trace to the initial energy. -/
theorem geometricWalkEnergy_retained_top_trace
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    {t : ℝ} (ht : 1 ≤ t) {a : ℝ} (ha : 0 ≤ a)
    [FiniteDimensional ℝ (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)] :
    projectionTrace (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)
        (geometricWalkEnergy ρ S hS k t) ≤
      projectionTrace (compactHighSpace (geometricWalkEnergy ρ S hS k t) a)
        (walkEnergyAt ρ S hS k 1) := by
  let A := geometricWalkEnergy ρ S hS k t
  let U := compactHighSpace A a
  have havg := compactHighSpace_energyAveraging_trace_le ρ S hS A
    (geometricWalkEnergy_positive ρ S hS k ht) (geometricWalkEnergy_compact ρ S hS k ht) ha
  have he := congrArg (projectionTrace U) (geometricWalkEnergy_resolvent ρ S hS k ht)
  simp only [map_sub, map_smul, smul_eq_mul] at he
  have hm := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr havg)
  change projectionTrace U A ≤ projectionTrace U (walkEnergyAt ρ S hS k 1)
  nlinarith

/-- The actual top space has the paper's dimension, gap, and retained-energy
bounds. The generator leakage estimate remains a separate obligation. -/
theorem geometricWalkEnergy_exists_top_retained
    (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t : ℝ} (ht : 1 ≤ t) :
    let A := geometricWalkEnergy ρ S hS k t
    ∃ h ∈ Set.Icc (‖A‖ / 2) (3 * ‖A‖ / 4),
      (∀ μ ∈ spectrum ℝ A, ‖A‖ ^ 2 / 64 ≤ |h - μ|) ∧
      ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
        U = compactHighSpace A h ∧ A * U.starProjection = U.starProjection * A ∧
        (1 : ℕ) ≤ Module.finrank ℝ U ∧ (Module.finrank ℝ U : ℝ) ≤ 2 / ‖A‖ ∧
        projectionTrace U A ≤ projectionTrace U (walkEnergyAt ρ S hS k 1) ∧
        (Module.finrank ℝ U : ℝ) * ‖A‖ / 2 ≤ projectionTrace U A := by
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
  refine ⟨h, hh, hgap, U, inferInstance, rfl,
    compactHighSpace_projection_commute A hp.isSymmetric h,
    Nat.one_le_iff_ne_zero.mpr (fun hz => hU (Submodule.finrank_eq_zero.mp hz)),
    geometricWalkEnergy_top_rank_bound ρ S hS k henergy U ht hn hlo,
    geometricWalkEnergy_retained_top_trace ρ S hS k ht hh0.le, ?_⟩
  simpa only [mul_div_assoc] using rank_mul_le_projectionTrace U A hlo

end Vtlean.Finitary
