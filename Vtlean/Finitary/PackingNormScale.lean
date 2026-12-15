import Vtlean.Finitary.PackingTimeLadder

/-! # The packing ladder scale supplies the good-time norm scale -/

namespace Vtlean.Finitary

/-- The single manuscript ladder threshold supplies the logarithmic absorption
budget at the original radius, including the actual generator count. -/
theorem packing_ladder_supplies_compression_scale {R d r C : ℝ}
    (hR : 1 ≤ R) (hL : 1 ≤ Real.log R) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hrub : r ≤ 10 * d * Real.log R) (n : ℕ)
    (hscale : packingLadderScaleConstant C n * ((C * d) ^ (1 / (n : ℝ)) +
      Real.log (d * Real.log R) + 1) ≤ Real.log R) :
    100000000 * (Real.log d + Real.log r + 1) ≤ Real.log R := by
  have hK : 1 ≤ (C * d) ^ (1 / (n : ℝ)) :=
    Real.one_le_rpow (by nlinarith : 1 ≤ C * d) (by positivity)
  have hraw := packing_ladder_scale_of_log_radius hC hK
    (Real.log_nonneg (by nlinarith : 1 ≤ d * Real.log R)) n hscale
  obtain ⟨ha, haub⟩ := packingRadiusExponent_bounds n
  obtain ⟨hbudget, _, _⟩ := packing_manuscript_log_scale hR hL hd hr hC hK
    ha haub hrub hraw
  have hlogd : Real.log d ≤ Real.log (C * d) :=
    Real.log_le_log (by linarith : 0 < d) (by nlinarith : d ≤ C * d)
  rw [Real.log_rpow (by linarith : 0 < R)] at hbudget
  have hL0 := Real.log_nonneg hR
  nlinarith

end Vtlean.Finitary
