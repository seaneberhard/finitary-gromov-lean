import Vtlean.Finitary.DerivedScale
import Vtlean.Finitary.OriginalMetricDerived

/-! # Logarithmic word budgets for the original-metric multiscale construction -/

namespace Vtlean.Finitary

/-- The new manuscript depth is `ceil(log₂(log R))+3`. -/
noncomputable def originalMetricDepth (R : ℝ) : ℕ := derivedDepth R + 2

/-- The penultimate squaring exponent dominates `4 log R`. -/
theorem originalMetricDepth_power_lower {R : ℝ} (hL : 0 < Real.log R) :
    4 * Real.log R ≤ (2 : ℝ) ^ (originalMetricDepth R - 1) := by
  have hpos : 1 ≤ derivedDepth R := by simp [derivedDepth]
  have heq : originalMetricDepth R - 1 = (derivedDepth R - 1) + 2 := by
    dsimp only [originalMetricDepth]; omega
  calc
    _ ≤ 4 * (2 : ℝ) ^ (derivedDepth R - 1) :=
      mul_le_mul_of_nonneg_left (derivedDepth_power_lower hL) (by norm_num)
    _ = _ := by rw [heq, pow_add]; norm_num; ring

/-- The exact new depth stays logarithmic in the outer logarithmic radius. -/
theorem originalMetricDepth_bounds {R : ℝ} (hL : 100000 ≤ Real.log R) :
    1 ≤ originalMetricDepth R ∧ (originalMetricDepth R : ℝ) ≤ 6 * Real.log (Real.log R) := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; exact this
  have hlog4 : 1 ≤ Real.log (4 : ℝ) := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num at h; linarith
  have hlogL : 1 ≤ Real.log (Real.log R) :=
    hlog4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hdepth := derivedDepth_bounds hL
  constructor
  · dsimp only [originalMetricDepth]; omega
  · dsimp only [originalMetricDepth]; push_cast; linarith

/-- The exact new depth improves the already proved initial decay to `R⁻⁴`. -/
theorem original_metric_initial_decay {R : ℝ} (hR : 1 < R) :
    (0.04 : ℝ) ^ (2 ^ (originalMetricDepth R - 1)) ≤ R ^ (-4 : ℝ) := by
  have hpos : 1 ≤ derivedDepth R := by simp [derivedDepth]
  have heq : originalMetricDepth R - 1 = (derivedDepth R - 1) + 2 := by
    dsimp only [originalMetricDepth]; omega
  rw [heq, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, pow_mul]
  calc
    _ ≤ (R ^ (-1 : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (derived_initial_decay hR) 4
    _ = R ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ R by linarith)]; norm_num

/-- The actual penultimate-entry envelope has the required selected-radius
power once the stated recurrence error budget is supplied. -/
theorem original_metric_terminal_entry_bound {R a ν : ℝ} (hR : 1 < R)
    (haub : a ≤ 0.1) (herror : 2 * ν ≤ 0.5 * (R ^ a) ^ (-2.5 : ℝ)) :
    0.25 * (0.04 : ℝ) ^ (2 ^ (originalMetricDepth R - 1)) + 2 * ν ≤
      (R ^ a) ^ (-2.5 : ℝ) := by
  have hi := original_metric_initial_decay hR
  have hp : R ^ (-4 : ℝ) ≤ (R ^ a) ^ (-2.5 : ℝ) := by
    rw [← Real.rpow_mul (show 0 ≤ R by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hR.le (by linarith)
  have hn : 0 ≤ (R ^ a) ^ (-2.5 : ℝ) :=
    Real.rpow_nonneg (Real.rpow_nonneg (show 0 ≤ R by linarith) a) _
  linarith

/-- The base-four cumulative multiplier is at most the twelfth power of `log R`. -/
theorem originalMetricDepth_four_power_le {R : ℝ} (hL : 100000 ≤ Real.log R) :
    (4 : ℝ) ^ originalMetricDepth R ≤ (Real.log R) ^ (12 : ℕ) := by
  have hLp : 0 < Real.log R := by linarith
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hp := Real.log_pow (2 : ℝ) 2
  norm_num at hc hp
  have hlog4 : Real.log 4 ≤ 2 := by linarith
  have hdepth := (originalMetricDepth_bounds hL).2
  have hlogL : 0 ≤ Real.log (Real.log R) := Real.log_nonneg (by linarith)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]
  have h := mul_le_mul hdepth hlog4 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
    (show 0 ≤ 6 * Real.log (Real.log R) by positivity)
  norm_num at h ⊢
  linarith

/-- The actual dyadic Milnor parameter is linear in `d log R`, with no
assumption that `d≤log R`. -/
theorem original_metric_milnor_depth_le {R d : ℝ} (hd : 1 ≤ d) (hL : 100000 ≤ Real.log R) :
    ((dyadicAnnuli R d + 1 : ℕ) : ℝ) ≤ 3 * d * Real.log R := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; exact this
  have hdL : 2 ≤ d * Real.log R := by nlinarith
  have hq : d * Real.log R / Real.log 2 ≤ 2 * d * Real.log R := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith [mul_nonneg (show 0 ≤ d * Real.log R by positivity)
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith)]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ d * Real.log R / Real.log 2 by positivity)
  simp only [dyadicAnnuli, Nat.cast_add, Nat.cast_one]
  linarith

/-- The collision and terminal Milnor radii fit, and the full base-four word
budget is paid by a single logarithm. The manuscript's squared-logarithm
condition is therefore more than is needed for these word lengths. -/
theorem original_metric_word_budgets {R d ω : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hL : 100000 ≤ Real.log R) (hω : 0 < ω) (hωmax : ω ≤ 0.001)
    (hscale : 10000 * (Real.log (d * Real.log R) + 1) ≤ ω * Real.log R) :
    let m := dyadicAnnuli R d + 1
    let w := R ^ (ω / 100)
    let W := R ^ ω
    (m : ℝ) ≤ w ∧
      (m : ℝ) * ((m : ℝ) + 2 * w + 1) ≤ R ∧
      (4 : ℝ) ^ originalMetricDepth R * (4 * w + (m : ℝ)) ≤ W ∧
      (m : ℝ) * ((m : ℝ) + 4 * W + 1) ≤ R := by
  dsimp only
  have hRp : 0 < R := by linarith
  have hLp : 0 < Real.log R := by linarith
  have hdLp : 0 < d * Real.log R := by positivity
  have hH : 0 ≤ Real.log (d * Real.log R) := Real.log_nonneg (by nlinarith)
  have hlogL : Real.log (Real.log R) ≤ Real.log (d * Real.log R) :=
    Real.log_le_log hLp (by nlinarith)
  have hm : ((dyadicAnnuli R d + 1 : ℕ) : ℝ) ≤ R ^ (ω / 100) := by
    apply (original_metric_milnor_depth_le hd hL).trans
    apply Real.le_rpow_of_log_le hRp
    rw [show 3 * d * Real.log R = 3 * (d * Real.log R) by ring,
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hdLp.ne']
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hw : 1 ≤ R ^ (ω / 100) := Real.one_le_rpow hR (by positivity)
  have hW : 1 ≤ R ^ ω := Real.one_le_rpow hR hω.le
  have hwW : R ^ (ω / 100) ≤ R ^ ω :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hmW := hm.trans hwW
  have hlength : (4 : ℝ) ^ originalMetricDepth R * (4 * R ^ (ω / 100) +
      ((dyadicAnnuli R d + 1 : ℕ) : ℝ)) ≤ R ^ ω := by
    have hb : 4 * R ^ (ω / 100) + ((dyadicAnnuli R d + 1 : ℕ) : ℝ) ≤
        5 * R ^ (ω / 100) := by linarith
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (4 : ℝ) ^ originalMetricDepth R)).trans
    apply Real.le_rpow_of_log_le hRp
    rw [Real.log_mul (by positivity : (4 : ℝ) ^ originalMetricDepth R ≠ 0) (by positivity),
      Real.log_pow, Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (by positivity),
      Real.log_rpow hRp]
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have hp := Real.log_pow (2 : ℝ) 2
      norm_num at hc hp; linarith
    have hcost := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg (originalMetricDepth R))
    have hdepth := (originalMetricDepth_bounds hL).2
    have hc5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hrad : ((dyadicAnnuli R d + 1 : ℕ) : ℝ) *
      (((dyadicAnnuli R d + 1 : ℕ) : ℝ) + 4 * R ^ ω + 1) ≤ R := by
    have h6 : (6 : ℝ) ≤ R ^ (1 - 2 * ω) := by
      rw [Real.rpow_def_of_pos hRp]
      have he := Real.add_one_le_exp (Real.log R * (1 - 2 * ω))
      nlinarith
    calc
      _ ≤ 6 * (R ^ ω) ^ (2 : ℕ) := by
        have hb : ((dyadicAnnuli R d + 1 : ℕ) : ℝ) + 4 * R ^ ω + 1 ≤ 6 * R ^ ω := by linarith
        have h := mul_le_mul hmW hb (by positivity) (by positivity : 0 ≤ R ^ ω)
        nlinarith
      _ = 6 * R ^ (2 * ω) := by
        rw [← Real.rpow_natCast (R ^ ω) 2, ← Real.rpow_mul hRp.le, Nat.cast_ofNat,
          show ω * (2 : ℝ) = 2 * ω by ring]
      _ ≤ R ^ (1 - 2 * ω) * R ^ (2 * ω) :=
        mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hRp.le _)
      _ = R := by
        rw [← Real.rpow_add hRp, show (1 - 2 * ω) + 2 * ω = 1 by ring, Real.rpow_one]
  refine ⟨hm, ?_, hlength, hrad⟩
  exact (mul_le_mul_of_nonneg_left
    (show ((dyadicAnnuli R d + 1 : ℕ) : ℝ) + 2 * R ^ (ω / 100) + 1 ≤
      ((dyadicAnnuli R d + 1 : ℕ) : ℝ) + 4 * R ^ ω + 1 by linarith)
    (Nat.cast_nonneg _)).trans hrad

/-- The manuscript word budget supplies the preceding linear logarithmic
budget, with a constant depending only on the smallest radius exponent. -/
theorem original_metric_word_scale_of_squared_log {R d a κ : ℝ}
    (hd : 1 ≤ d) (hL : 100000 ≤ Real.log R) (ha : 0 < a) (haub : a ≤ 0.1)
    (hκ : 0 < κ) (hκmax : κ ≤ 0.001)
    (hscale : (2000000 / a) * (Real.log (d * Real.log R)) ^ 2 ≤ κ * Real.log R) :
    0 < a * κ / 100 ∧ a * κ / 100 ≤ 0.001 ∧
      10000 * (Real.log (d * Real.log R) + 1) ≤ (a * κ / 100) * Real.log R := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; exact this
  have hlog4 : 1 ≤ Real.log (4 : ℝ) := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num at h; linarith
  have hH : 1 ≤ Real.log (d * Real.log R) :=
    hlog4.trans (Real.log_le_log (by norm_num) (by nlinarith))
  have hb := mul_le_mul_of_nonneg_left hscale ha.le
  have heq : a * ((2000000 / a) * Real.log (d * Real.log R) ^ 2) =
      2000000 * Real.log (d * Real.log R) ^ 2 := by field_simp
  rw [heq] at hb
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ Real.log (d * Real.log R) - 1 by linarith)
      (show 0 ≤ Real.log (d * Real.log R) + 1 by linarith)]

/-- The separated translates fit at the selected old radius, including the
literal floor-product condition used by actual word balls. -/
theorem original_metric_selected_room {R a κ ω : ℝ} (hR : 1 ≤ R)
    (hgap : 1 ≤ (a * κ - ω) * Real.log R) :
    R ^ ω * R ^ (a * (1 - κ)) + R ^ a / 2 ≤ R ^ a ∧
      ⌊R ^ ω⌋₊ * ⌊R ^ (a * (1 - κ))⌋₊ + ⌊R ^ a / 2⌋₊ ≤ ⌊R ^ a⌋₊ := by
  have hRp : 0 < R := by linarith
  have hprod : 2 * (R ^ ω * R ^ (a * (1 - κ))) ≤ R ^ a := by
    apply Real.le_rpow_of_log_le hRp
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      Real.log_mul (by positivity : R ^ ω ≠ 0) (by positivity),
      Real.log_rpow hRp, Real.log_rpow hRp]
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith
  have hroom : R ^ ω * R ^ (a * (1 - κ)) + R ^ a / 2 ≤ R ^ a := by linarith
  refine ⟨hroom, ?_⟩
  apply Nat.le_floor
  push_cast
  have hmul := mul_le_mul (Nat.floor_le (Real.rpow_nonneg hRp.le ω))
    (Nat.floor_le (Real.rpow_nonneg hRp.le (a * (1 - κ))))
    (Nat.cast_nonneg _) (Real.rpow_nonneg hRp.le ω)
  have hhalf := Nat.floor_le (show 0 ≤ R ^ a / 2 by positivity)
  linarith

/-- Every other inner radius, and the outer radius by taking `a=1`, has the
required literal floored word containment. -/
theorem original_metric_other_room {R a κ ω : ℝ} (hR : 1 ≤ R) (hω : ω ≤ a * κ) :
    R ^ ω * R ^ (a * (1 - κ)) ≤ R ^ a ∧
      ⌊R ^ ω⌋₊ * ⌊R ^ (a * (1 - κ))⌋₊ ≤ ⌊R ^ a⌋₊ := by
  have hRp : 0 < R := by linarith
  have hroom : R ^ ω * R ^ (a * (1 - κ)) ≤ R ^ a := by
    rw [← Real.rpow_add hRp]
    exact Real.rpow_le_rpow_of_exponent_le hR (by nlinarith)
  refine ⟨hroom, ?_⟩
  apply Nat.le_floor
  push_cast
  exact (mul_le_mul (Nat.floor_le (Real.rpow_nonneg hRp.le ω))
    (Nat.floor_le (Real.rpow_nonneg hRp.le (a * (1 - κ))))
    (Nat.cast_nonneg _) (Real.rpow_nonneg hRp.le ω)).trans hroom

end Vtlean.Finitary
