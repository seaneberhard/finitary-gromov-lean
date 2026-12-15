import Vtlean.Finitary.MultiscaleExponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Inverting the proved degree scale into logarithmic growth -/

namespace Vtlean.Finitary

noncomputable def multiscaleGrowthCoefficient (C p : ℝ) : ℝ :=
  min 1 (C ^ (-(1 / p)))

theorem multiscaleGrowthCoefficient_bounds {C p : ℝ} (hC : 0 < C) :
    0 < multiscaleGrowthCoefficient C p ∧ multiscaleGrowthCoefficient C p ≤ 1 :=
  ⟨lt_min zero_lt_one (Real.rpow_pos_of_pos hC _), min_le_left _ _⟩

/-- The genuine degree-scale contradiction gives the improved exponent, with
small logarithmic radii paid by linear growth. No limiting argument is used. -/
theorem log_growth_of_multiscale_degree_bound {C p L V : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hL : 0 ≤ L) (hlinear : L ≤ V)
    (hscale : 1 ≤ L → L < C * (V / L) ^ p) :
    multiscaleGrowthCoefficient C p * L ^ (1 + 1 / p) ≤ V := by
  by_cases hlarge : 1 ≤ L
  · have hLp : 0 < L := by linarith
    have hVp : 0 < V := by linarith
    have hfrac : L / C ≤ (V / L) ^ p := by
      apply (div_le_iff₀ hC).mpr
      nlinarith [hscale hlarge]
    have hroot := Real.rpow_le_rpow (div_nonneg hL hC.le) hfrac
      (show 0 ≤ 1 / p by positivity)
    rw [← Real.rpow_mul (div_nonneg hVp.le hLp.le),
      mul_one_div_cancel hp.ne', Real.rpow_one] at hroot
    have hpower : C ^ (-(1 / p)) * L ^ (1 + 1 / p) = (L / C) ^ (1 / p) * L := by
      rw [Real.rpow_add hLp, Real.rpow_one, Real.div_rpow hL hC.le, Real.rpow_neg hC.le]
      ring
    calc
      _ ≤ C ^ (-(1 / p)) * L ^ (1 + 1 / p) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hL _)
      _ = (L / C) ^ (1 / p) * L := hpower
      _ ≤ (V / L) * L := mul_le_mul_of_nonneg_right hroot hL
      _ = V := div_mul_cancel₀ V hLp.ne'
  · have hpow : L ^ (1 + 1 / p) ≤ L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hL
        (le_of_lt (lt_of_not_ge hlarge)) (by norm_num : (0 : ℝ) ≤ 1)
        (show 1 ≤ 1 + 1 / p by linarith [one_div_pos.mpr hp])
    calc
      _ ≤ 1 * L ^ (1 + 1 / p) := mul_le_mul_of_nonneg_right
        (multiscaleGrowthCoefficient_bounds hC).2 (Real.rpow_nonneg hL _)
      _ = L ^ (1 + 1 / p) := one_mul _
      _ ≤ L := hpow
      _ ≤ V := hlinear

/-- Taking a positive real root of an actual logarithmic growth inequality. -/
theorem log_radius_le_of_log_growth {b a L V : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hL : 0 ≤ L) (hgrowth : b * L ^ a ≤ V) :
    L ≤ b ^ (-(1 / a)) * V ^ (1 / a) := by
  have hV : 0 ≤ V := (mul_nonneg hb.le (Real.rpow_nonneg hL a)).trans hgrowth
  have hfrac : L ^ a ≤ V / b := (le_div_iff₀ hb).mpr (by nlinarith)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hL a) hfrac
    (show 0 ≤ 1 / a by positivity)
  rw [← Real.rpow_mul hL, mul_one_div_cancel ha.ne', Real.rpow_one,
    Real.div_rpow hV hb.le] at hroot
  simpa only [Real.rpow_neg hb.le, div_eq_mul_inv, mul_comm] using hroot

end Vtlean.Finitary
