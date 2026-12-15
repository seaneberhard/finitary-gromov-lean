import Vtlean.Finitary.GeometricCoefficientSpace

/-! # Function and operator bounds for the same actual geometric top space -/

namespace Vtlean.Finitary

open InnerProductSpace
open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Properties of a selected actual top space, retaining the same ambient
projection used by packing. Its coefficient functions are faithful, and the
operator fields use that same projection. -/
structure GeometricTopPackage (ρ : G →* E ≃ₗᵢ[ℝ] E) (S : Finset G)
    (hS : S.Nonempty) (k : E) (t cut : ℝ) (V : Submodule ℝ E)
    [FiniteDimensional ℝ V] : Prop where
  topSpace : V = compactHighSpace (geometricWalkEnergy ρ S hS k t) cut
  contained : V ≤ coefficientSpace ρ k
  faithful : Function.Injective (fun v : V => coefficientMap ρ k (v : E))
  gradient : ∀ (v : E) (x : G), (S.card : ℝ)⁻¹ * ∑ s ∈ S,
    (coefficientMap ρ k v (x * s) - coefficientMap ρ k v x) ^ 2 ≤ ‖v‖ ^ 2
  commutes : geometricWalkEnergy ρ S hS k t * V.starProjection =
    V.starProjection * geometricWalkEnergy ρ S hS k t
  rank_pos : (1 : ℕ) ≤ Module.finrank ℝ V
  rank_le : (Module.finrank ℝ V : ℝ) ≤ 2 / ‖geometricWalkEnergy ρ S hS k t‖
  retained : projectionTrace V (geometricWalkEnergy ρ S hS k t) ≤
    projectionTrace V (walkEnergyAt ρ S hS k 1)
  retained_rank : (Module.finrank ℝ V : ℝ) * ‖geometricWalkEnergy ρ S hS k t‖ / 2 ≤
    projectionTrace V (walkEnergyAt ρ S hS k 1)
  leakage : ∀ s ∈ S,
    ‖projectionLeakage V (ρ s).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      128 * Real.sqrt (S.card : ℝ) /
        (‖geometricWalkEnergy ρ S hS k t‖ ^ 2 * Real.sqrt t)

/-- An actual cutoff selected by the packing construction supplies all function,
dimension, retained-energy and leakage fields for that very same top space. -/
theorem geometricTopPackage_of_cutoff (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E)
    (henergy : (S.card : ℝ)⁻¹ * ∑ s ∈ S, ‖ρ s k - k‖ ^ 2 = 1)
    {t cut : ℝ} (ht : 2 ≤ t)
    (hcut : cut ∈ Set.Icc (‖geometricWalkEnergy ρ S hS k t‖ / 2)
      (3 * ‖geometricWalkEnergy ρ S hS k t‖ / 4))
    (hgap : ∀ μ ∈ spectrum ℝ (geometricWalkEnergy ρ S hS k t),
      ‖geometricWalkEnergy ρ S hS k t‖ ^ 2 / 64 ≤ |cut - μ|)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hV : V = compactHighSpace (geometricWalkEnergy ρ S hS k t) cut) :
    GeometricTopPackage ρ S hS k t cut V := by
  subst V
  let A := geometricWalkEnergy ρ S hS k t
  let V := compactHighSpace A cut
  have ht1 : 1 ≤ t := by linarith
  have hpos : A.IsPositive := geometricWalkEnergy_positive ρ S hS k ht1
  have hc : IsCompactOperator A := geometricWalkEnergy_compact ρ S hS k ht1
  have hn : 0 < ‖A‖ := geometricWalkEnergy_norm_pos ρ S hS k henergy ht1
  have hcutpos : 0 < cut := by linarith [hcut.1]
  have hne : V ≠ ⊥ := compactHighSpace_ne_bot A hpos hc hcutpos (by linarith [hcut.2])
  have hlo (v : V) : (‖A‖ / 2) * ‖(v : E)‖ ^ 2 ≤ ⟪A v, (v : E)⟫_ℝ :=
    (mul_le_mul_of_nonneg_right hcut.1 (sq_nonneg _)).trans
      (compactHighSpace_quadratic_lower A hpos.isSymmetric cut v)
  have hret := geometricWalkEnergy_retained_top_trace ρ S hS k ht1 hcutpos.le
  have htr := rank_mul_le_projectionTrace V A hlo
  refine ⟨rfl, geometricWalkEnergy_top_le_coefficientSpace ρ S hS k ht1 hcutpos,
    coefficientMap_injective_geometricTop ρ S hS k ht1 hcutpos,
    fun v x => coefficient_gradient_bound ρ S k v henergy x,
    compactHighSpace_projection_commute A hpos.isSymmetric cut,
    Nat.one_le_iff_ne_zero.mpr (fun hz => hne (Submodule.finrank_eq_zero.mp hz)),
    geometricWalkEnergy_top_rank_bound ρ S hS k henergy V ht1 hn hlo,
    hret, ?_, ?_⟩
  · change (Module.finrank ℝ V : ℝ) * ‖A‖ / 2 ≤ projectionTrace V (walkEnergyAt ρ S hS k 1)
    have hlow : (Module.finrank ℝ V : ℝ) * ‖A‖ / 2 ≤ projectionTrace V A := by
      simpa only [mul_div_assoc] using htr
    exact hlow.trans hret
  · intro s hs
    exact geometricWalkEnergy_top_leakage_norm_le ρ S hS k henergy ht hcutpos hgap hs

end Vtlean.Finitary
