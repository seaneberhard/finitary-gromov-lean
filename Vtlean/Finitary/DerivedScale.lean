import Vtlean.Finitary.BoxScale
import Vtlean.Finitary.DerivedContraction

/-! # Depth and terminal contraction at the manuscript's real radii -/

namespace Vtlean.Finitary

/-- The manuscript's logarithmic derived depth, including its terminal step. -/
noncomputable def derivedDepth (R : ℝ) : ℕ := dyadicAnnuli (Real.log R) 1 + 1

/-- There are enough squaring iterations to dominate `log R`. -/
theorem derivedDepth_power_lower {R : ℝ} (hx : 0 < Real.log R) :
    Real.log R ≤ (2 : ℝ) ^ (derivedDepth R - 1) := by
  simpa [derivedDepth] using polynomial_le_dyadic hx 1

/-- The chosen number of derived steps is positive and at most a constant times `log log R`. -/
theorem derivedDepth_bounds {R : ℝ} (hx : 100000 ≤ Real.log R) :
    1 ≤ derivedDepth R ∧ (derivedDepth R : ℝ) ≤ 4 * Real.log (Real.log R) := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    exact this
  have hlog4 : 1 ≤ Real.log (4 : ℝ) := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num at h
    linarith
  have hlogx : 1 ≤ Real.log (Real.log R) :=
    hlog4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hquot : Real.log (Real.log R) / Real.log 2 ≤ 2 * Real.log (Real.log R) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ Real.log (Real.log R) / Real.log 2 by positivity)
  constructor
  · simp [derivedDepth]
  · simp only [derivedDepth, dyadicAnnuli, one_mul, Nat.cast_add, Nat.cast_one]
    linarith

/-- The doubly exponential initial term is bounded by `R⁻¹`. -/
theorem derived_initial_decay {R : ℝ} (hR : 1 < R) :
    (0.04 : ℝ) ^ (2 ^ (derivedDepth R - 1)) ≤ R ^ (-1 : ℝ) := by
  have hN := derivedDepth_power_lower (Real.log_pos hR)
  have hlog : Real.log (0.04 : ℝ) ≤ -1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 0.2)
    have hp := Real.log_pow (0.2 : ℝ) 2
    norm_num at hp
    linarith
  apply (Real.log_le_log_iff (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos (by linarith) _)).mp
  rw [Real.log_pow, Real.log_rpow (by linarith : 0 < R)]
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (2 ^ (derivedDepth R - 1)))
  push_cast at hmul ⊢
  nlinarith

end Vtlean.Finitary
