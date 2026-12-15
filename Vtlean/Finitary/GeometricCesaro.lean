import Vtlean.Finitary.GeometricCovariance
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Comparison of geometric and finite-time covariance averages -/

namespace Vtlean.Finitary

/-- Every one of the first `m` geometric weights is at least `1/(4m)`. -/
theorem geometric_weight_lower {m i : ℕ} (hm : 2 ≤ m) (hi : i < m) :
    1 / (4 * (m : ℝ)) ≤ (m : ℝ)⁻¹ * (1 - (m : ℝ)⁻¹) ^ i := by
  have hm1 : 1 ≤ m := by omega
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnpos : 0 < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hn : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [Nat.cast_sub hm1]
  have hq : 1 - (m : ℝ)⁻¹ = (1 + ((m - 1 : ℕ) : ℝ)⁻¹)⁻¹ := by
    rw [hn]
    have hnpos' : 0 < (m : ℝ) - 1 := by rw [← hn]; exact hnpos
    have hden : 1 + ((m : ℝ) - 1)⁻¹ ≠ 0 := by positivity
    field_simp [hmpos.ne', hnpos'.ne', hden]
    ring
  have hexp : (1 + ((m - 1 : ℕ) : ℝ)⁻¹) ^ (m - 1) ≤ 4 :=
    Real.one_add_inv_pow_le_exp.trans (by linarith [Real.exp_one_lt_three])
  have hpowpos : 0 < (1 + ((m - 1 : ℕ) : ℝ)⁻¹) ^ (m - 1) := by positivity
  have hlow : (1 / 4 : ℝ) ≤ (1 - (m : ℝ)⁻¹) ^ (m - 1) := by
    rw [hq, inv_pow]
    simpa only [one_div] using (one_div_le_one_div_of_le hpowpos hexp)
  have hq0 : 0 ≤ 1 - (m : ℝ)⁻¹ :=
    (geometricTimeAverage_discount_bounds (by exact_mod_cast hm1)).1
  have hq1 : 1 - (m : ℝ)⁻¹ ≤ 1 := by
    have := inv_nonneg.mpr hmpos.le
    linarith
  have hexponents : (1 - (m : ℝ)⁻¹) ^ (m - 1) ≤ (1 - (m : ℝ)⁻¹) ^ i :=
    pow_le_pow_of_le_one hq0 hq1 (by omega)
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hexponents) (inv_nonneg.mpr hmpos.le)
  simpa only [div_eq_mul_inv, mul_inv_rev, one_mul] using hmul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- A positive convergent operator series dominates each finite partial sum. -/
theorem positiveSeries_partial_le {A : ℕ → E →L[ℝ] E} {B : E →L[ℝ] E}
    (hA : ∀ n, (A n).IsPositive) (hsum : HasSum A B) (n : ℕ) :
    (∑ i ∈ Finset.range n, A i) ≤ B := by
  apply ContinuousLinearMap.le_def.mpr
  apply isPositive_of_hasSum (fun i => hA (i + n))
  exact (hasSum_nat_add_iff' n).mpr hsum

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The comparison is in positive-operator order on the actual Hilbert space. -/
theorem geometricWalkEnergy_ge_cesaro (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) {m : ℕ} (hm : 2 ≤ m) :
    (1 / 4 : ℝ) • averagedWalkEnergy ρ S hS k m ≤ geometricWalkEnergy ρ S hS k m := by
  have ht : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hq := (geometricTimeAverage_discount_bounds ht).1
  have hpos (n : ℕ) :
      ((energyAveraging ρ S ^ n) (walkEnergyAt ρ S hS k 1)).IsPositive := by
    rw [← expected_walkEnergyAt ρ S hS k n]
    exact pmfIntegral_positive _ (generatorWalk_support_finite S hS n 1) _
      (walkEnergyAt_positive ρ S hS k)
  have hpartial := positiveSeries_partial_le
    (fun n => (hpos n).smul_of_nonneg
      (by positivity : 0 ≤ (m : ℝ)⁻¹ * (1 - (m : ℝ)⁻¹) ^ n))
    (geometricWalkEnergy_hasSum ρ S hS k ht) m
  apply le_trans _ hpartial
  rw [averagedWalkEnergy_eq_iterates, smul_smul, Finset.smul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply smul_le_smul_of_nonneg_right
  · simpa only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_comm] using
      geometric_weight_lower hm (Finset.mem_range.mp hi)
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (hpos i)

end Vtlean.Finitary
