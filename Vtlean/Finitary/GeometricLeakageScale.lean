import Vtlean.Finitary.PackingUniformScale
import Vtlean.Finitary.GeometricTopPackage
import Vtlean.Finitary.BoxContraction

/-! # Power decay of the actual geometric projection leakage -/

namespace Vtlean.Finitary

/-- The existing packing absorption factors give the stronger leakage decay
needed by original-metric group reduction. Rank is absent from the estimate. -/
theorem geometric_leakage_le_rpow_of_log {radius B r lam : ℝ}
    (hρ : 1 ≤ radius) (hB : 1 ≤ B) (hr : 1 ≤ r)
    (hscale : 100000000 * (Real.log B + Real.log r + 1) ≤ Real.log radius)
    (hlam : B⁻¹ ≤ lam) :
    128 * Real.sqrt r / (lam ^ 2 * Real.sqrt (radius ^ (6 : ℕ))) ≤ radius ^ (-2.9 : ℝ) := by
  have hρp : 0 < radius := by linarith
  have hBp : 0 < B := by linarith
  obtain ⟨hc, hBpow, hrpow⟩ := compression_scale_factors hρ hB hr hscale
  have hlamlow : radius ^ (-0.001 : ℝ) ≤ lam := by
    rw [Real.rpow_neg hρp.le]
    exact ((inv_le_inv₀ (Real.rpow_pos_of_pos hρp _) hBp).mpr hBpow).trans hlam
  have htime : Real.sqrt (radius ^ (6 : ℕ)) = radius ^ (3 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hρp.le]
    norm_num
  have hsqrtr : Real.sqrt r ≤ r := by
    have h := Real.sq_sqrt (show 0 ≤ r by linarith)
    nlinarith [Real.sqrt_nonneg r]
  have hnum := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 128) (Real.sqrt_nonneg r)
    (show (128 : ℝ) ≤ radius ^ (0.001 : ℝ) by linarith) (hsqrtr.trans hrpow)
  have hlsq : radius ^ (-0.002 : ℝ) ≤ lam ^ 2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hρp.le _) hlamlow 2
    rw [← Real.rpow_natCast (radius ^ _) 2, ← Real.rpow_mul hρp.le] at h
    norm_num at h ⊢
    exact h
  have hden : radius ^ (2.998 : ℝ) ≤ lam ^ 2 * Real.sqrt (radius ^ (6 : ℕ)) := by
    rw [htime]
    have h := mul_le_mul_of_nonneg_right hlsq (by positivity : 0 ≤ radius ^ (3 : ℕ))
    rw [← Real.rpow_natCast radius 3, ← Real.rpow_add hρp] at h
    norm_num at h ⊢
    exact h
  exact (div_le_rpow_sub hρp (by positivity : 0 ≤ 128 * Real.sqrt r) hnum hden).trans
    (Real.rpow_le_rpow_of_exponent_le hρ (by norm_num))

variable {G E : Type*} [Group G] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [DiscreteMeasurableSpace G] in
/-- The same projection as actual packing has power-decaying generator leakage
under the degree-proportional norm budget and manuscript logarithmic scale. -/
theorem geometricTopPackage_leakage_decay (ρ : G →* E ≃ₗᵢ[ℝ] E)
    (S : Finset G) (hS : S.Nonempty) (k : E) (V : Submodule ℝ E)
    [FiniteDimensional ℝ V] {R d C K a cut : ℝ}
    (hpkg : GeometricTopPackage ρ S hS k ((R ^ a) ^ (6 : ℕ)) cut V)
    (hR : 1 ≤ R) (hL : 1 ≤ Real.log R) (hd : 1 ≤ d)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (ha : 0 < a) (haub : a ≤ 0.1)
    (hrub : (S.card : ℝ) ≤ 10 * d * Real.log R)
    (hscale : 10000000000 * (C + K + Real.log (d * Real.log R) + 1) ≤ a * Real.log R)
    (hlam : (C * d)⁻¹ ≤ ‖geometricWalkEnergy ρ S hS k ((R ^ a) ^ (6 : ℕ))‖) :
    ∀ s ∈ S, ‖projectionLeakage V (orthogonalOperator (ρ s))‖ ≤ (R ^ a) ^ (-2.9 : ℝ) := by
  have hr : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.one_le_card.mpr hS
  have hρ := Real.one_le_rpow hR ha.le
  obtain ⟨hbudget, _, _⟩ := packing_manuscript_log_scale hR hL hd hr hC hK ha haub hrub hscale
  have hδ := geometric_leakage_le_rpow_of_log hρ (by nlinarith : 1 ≤ C * d) hr hbudget hlam
  intro s hs
  exact (hpkg.leakage s hs).trans hδ

end Vtlean.Finitary
