import Vtlean.Finitary.GeometricLeakageScale
import Vtlean.Finitary.OriginalMetricWordScale

/-! # Leakage, recurrence and vector-locality budgets at the selected radius -/

namespace Vtlean.Finitary

/-- Scalar budgets needed to turn the actual projection and derived generators
into a locally invariant packing observable. -/
structure MultiscaleLocalityGuards (radius r W m δ : ℝ) : Prop where
  collision : 4 * W * δ ≤ 0.008
  conjugator : W * δ ≤ radius ^ (-2.5 : ℝ)
  recurrence : 12 * δ * (W + m) ≤ 0.5 * radius ^ (-2.5 : ℝ)
  recurrenceSmall : 6 * δ * (W + m) ≤ 0.0625
  vector : 54 * radius ^ (2 : ℕ) * Real.sqrt r * radius ^ (-2.5 : ℝ) ≤ 1 / 4

/-- The previously proved small-power absorption and leakage decay supply
all remaining scalar group-reduction estimates uniformly. -/
theorem multiscale_locality_guards_of_factors {radius r W m δ : ℝ}
    (hρ : 1 ≤ radius) (hr : 1 ≤ r) (hW : 0 ≤ W) (_hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hc : 100000 ≤ radius ^ (0.001 : ℝ)) (hrpow : r ≤ radius ^ (0.001 : ℝ))
    (hWpow : W ≤ radius ^ (0.001 : ℝ)) (hmW : m ≤ W)
    (hδpow : δ ≤ radius ^ (-2.9 : ℝ)) :
    MultiscaleLocalityGuards radius r W m δ := by
  have hρp : 0 < radius := by linarith
  have hWδ : W * δ ≤ radius ^ (-2.899 : ℝ) := by
    have h := mul_le_rpow_add hρp hW hδ hWpow hδpow
    norm_num at h ⊢; exact h
  have h4Wδ : 4 * W * δ ≤ radius ^ (-2.898 : ℝ) := by
    have h := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hW hδ)
      (show (4 : ℝ) ≤ radius ^ (0.001 : ℝ) by linarith) hWδ
    norm_num at h ⊢
    simpa only [mul_assoc] using h
  have hsmall := negative_rpow_small hρ hc (by norm_num : (0.001 : ℝ) ≤ 2.898)
  have herr : 12 * δ * (W + m) ≤ 24 * (W * δ) := by
    have h := mul_le_mul_of_nonneg_right hmW hδ
    nlinarith
  have h48 : 48 * (W * δ) ≤ radius ^ (-2.898 : ℝ) := by
    have h := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 48) (mul_nonneg hW hδ)
      (show (48 : ℝ) ≤ radius ^ (0.001 : ℝ) by linarith) hWδ
    norm_num at h ⊢; exact h
  have hrec : 12 * δ * (W + m) ≤ 0.5 * radius ^ (-2.5 : ℝ) := by
    have hpow : radius ^ (-2.898 : ℝ) ≤ radius ^ (-2.5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)
    linarith
  have hτsmall := negative_rpow_small hρ hc (by norm_num : (0.001 : ℝ) ≤ 2.5)
  have hsqrtr : Real.sqrt r ≤ r := by
    have h := Real.sq_sqrt (show 0 ≤ r by linarith)
    nlinarith [Real.sqrt_nonneg r]
  have h54sqrt : 54 * Real.sqrt r ≤ radius ^ (0.002 : ℝ) := by
    have h := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 54) (Real.sqrt_nonneg r)
      (show (54 : ℝ) ≤ radius ^ (0.001 : ℝ) by linarith) (hsqrtr.trans hrpow)
    norm_num at h ⊢; exact h
  have hvector : 54 * radius ^ (2 : ℕ) * Real.sqrt r * radius ^ (-2.5 : ℝ) ≤
      radius ^ (-0.498 : ℝ) := by
    have h := mul_le_rpow_add hρp (by positivity : 0 ≤ 54 * Real.sqrt r)
      (by positivity : 0 ≤ radius ^ (2 : ℕ)) h54sqrt
      (show radius ^ (2 : ℕ) ≤ radius ^ (2 : ℝ) by rw [Real.rpow_two])
    have h' := mul_le_rpow_add hρp (by positivity : 0 ≤ 54 * Real.sqrt r * radius ^ (2 : ℕ))
      (Real.rpow_nonneg hρp.le _) h (le_refl (radius ^ (-2.5 : ℝ)))
    have hbound : 54 * Real.sqrt r * radius ^ (2 : ℕ) * radius ^ (-2.5 : ℝ) ≤
        radius ^ (-0.498 : ℝ) := by
      norm_num at h' ⊢; exact h'
    calc
      _ = 54 * Real.sqrt r * radius ^ (2 : ℕ) * radius ^ (-2.5 : ℝ) := by ring
      _ ≤ _ := hbound
  have hvsmall := negative_rpow_small hρ hc (by norm_num : (0.001 : ℝ) ≤ 0.498)
  refine ⟨by linarith, hWδ.trans (Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)),
    hrec, ?_, ?_⟩
  · linarith
  · linarith

/-- The actual geometric leakage formula and one logarithmic factor budget
imply the locality guards. The Milnor parameter and word budget remain actual
scalar quantities, rather than assumed contraction conclusions. -/
theorem multiscale_locality_guards_of_log {radius B r lam W m : ℝ}
    (hρ : 1 ≤ radius) (hB : 1 ≤ B) (hr : 1 ≤ r) (hW : 0 ≤ W) (hm : 0 ≤ m)
    (hscale : 100000000 * (Real.log B + Real.log r + 1) ≤ Real.log radius)
    (hlam : B⁻¹ ≤ lam) (hWpow : W ≤ radius ^ (0.001 : ℝ)) (hmW : m ≤ W) :
    MultiscaleLocalityGuards radius r W m
      (128 * Real.sqrt r / (lam ^ 2 * Real.sqrt (radius ^ (6 : ℕ)))) := by
  obtain ⟨hc, _, hrpow⟩ := compression_scale_factors hρ hB hr hscale
  exact multiscale_locality_guards_of_factors hρ hr hW hm (by positivity) hc hrpow hWpow hmW
    (geometric_leakage_le_rpow_of_log hρ hB hr hscale hlam)

/-- The new manuscript's analytic and word scales supply every guard for the
same selected geometric operator, as well as the actual integer translate room. -/
theorem multiscale_locality_guards_at_manuscript_radius {R d r C K a a₀ κ lam : ℝ}
    (hR : 1 ≤ R) (hL : 100000 ≤ Real.log R) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (ha₀ : 0 < a₀) (ha₀a : a₀ ≤ a) (haub : a ≤ 0.1)
    (hκ : 0 < κ) (hκmax : κ ≤ 0.001) (hrub : r ≤ 10 * d * Real.log R)
    (hscale : 10000000000 * (C + K + Real.log (d * Real.log R) + 1) ≤ a * Real.log R)
    (hword : (2000000 / a₀) * Real.log (d * Real.log R) ^ 2 ≤ κ * Real.log R)
    (hlam : (C * d)⁻¹ ≤ lam) :
    let ω := a₀ * κ / 100
    let radius := R ^ a
    let W := R ^ ω
    let m := dyadicAnnuli R d + 1
    MultiscaleLocalityGuards radius r W (m : ℝ)
      (128 * Real.sqrt r / (lam ^ 2 * Real.sqrt (radius ^ (6 : ℕ)))) ∧
    ⌊W⌋₊ * ⌊R ^ (a * (1 - κ))⌋₊ + ⌊radius / 2⌋₊ ≤ ⌊radius⌋₊ ∧
    ⌊W⌋₊ ≤ ⌊radius⌋₊ := by
  dsimp only
  have hRp : 0 < R := by linarith
  have ha : 0 < a := ha₀.trans_le ha₀a
  have hL0 : 0 ≤ Real.log R := by linarith
  obtain ⟨hω, hωmax, hlin⟩ := original_metric_word_scale_of_squared_log hd hL ha₀
    (ha₀a.trans haub) hκ hκmax hword
  obtain ⟨hmw, _, _, _⟩ := original_metric_word_budgets hR hd hL hω hωmax hlin
  have hwW : R ^ (a₀ * κ / 100 / 100) ≤ R ^ (a₀ * κ / 100) :=
    Real.rpow_le_rpow_of_exponent_le hR (by nlinarith)
  have hmW := hmw.trans hwW
  have hWpow : R ^ (a₀ * κ / 100) ≤ (R ^ a) ^ (0.001 : ℝ) := by
    rw [← Real.rpow_mul hRp.le]
    have hmul := mul_le_mul_of_nonneg_right ha₀a hκ.le
    have hmax := mul_le_mul_of_nonneg_left hκmax ha.le
    exact Real.rpow_le_rpow_of_exponent_le hR (by nlinarith)
  obtain ⟨hbudget, _, _⟩ := packing_manuscript_log_scale hR (by linarith : 1 ≤ Real.log R)
    hd hr hC hK ha haub hrub hscale
  have hguards := multiscale_locality_guards_of_log (Real.one_le_rpow hR ha.le)
    (by nlinarith : 1 ≤ C * d) hr (Real.rpow_nonneg hRp.le _) (Nat.cast_nonneg _)
    hbudget hlam hWpow hmW
  have hωa : 99 * (a₀ * κ / 100) ≤ a * κ - a₀ * κ / 100 := by
    have hmul := mul_le_mul_of_nonneg_right ha₀a hκ.le
    nlinarith
  have hgap : 1 ≤ (a * κ - a₀ * κ / 100) * Real.log R := by
    have hH : 0 ≤ Real.log (d * Real.log R) := Real.log_nonneg (by nlinarith)
    have h := mul_le_mul_of_nonneg_right hωa hL0
    nlinarith
  refine ⟨hguards, (original_metric_selected_room hR hgap).2, ?_⟩
  apply Nat.floor_mono
  apply hWpow.trans
  exact Real.rpow_le_self_of_one_le (Real.one_le_rpow hR ha.le) (by norm_num)

end Vtlean.Finitary
