import Vtlean.Finitary.CompressionScale
import Vtlean.Finitary.PackingWindowScale

/-! # Uniform scalar inputs for packing at a manuscript power radius

The existing logarithmic absorption estimates are reused at the selected
radius. The operator norm and rank remain actual quantitative inputs; no
entropy, covariance, or packing conclusion is assumed.
-/

namespace Vtlean.Finitary

/-- All scalar inputs of the rounded filtered-window packing theorem. -/
structure PackingScalarGuards (radius ε r K lam D : ℝ) : Prop where
  loglarge : 20 ≤ Real.log radius
  logscale : 14000 * K ≤ Real.log radius
  topTime : 2 ≤ radius ^ (6 : ℕ)
  lowerTime : Real.sqrt radius ≤ ((⌈2 * Real.sqrt radius⌉₊ - 1 : ℕ) : ℝ)
  covdrift : (⌊radius / 2⌋₊ : ℝ) * ε ≤ K * lam
  drift : (⌊radius / 2⌋₊ : ℝ) * ε ≤ 1
  noise : 1 ≤ (((⌈2 * Real.sqrt radius⌉₊ - 1 : ℕ) + 1 : ℕ) : ℝ) * K * lam
  size : 2 * r * (1 + (2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 + ε)) ≤
    9 * (((⌈2 * Real.sqrt radius⌉₊ - 1 : ℕ) + 1 : ℕ) : ℝ) * K * lam
  defect : 2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 + ε ≤ D * lam / 8
  leakage : 128 * Real.sqrt r / (lam ^ 2 * Real.sqrt (radius ^ (6 : ℕ))) ≤ 1 / 2
  totalError : 2 * (128 * Real.sqrt r / (lam ^ 2 * Real.sqrt (radius ^ (6 : ℕ)))) *
    (⌊radius / 2⌋₊ : ℝ) * Real.sqrt (3 * D * (⌊radius / 2⌋₊ : ℝ)) ≤ 1

/-- The original seed decay is stronger than inverse seventh-power decay at
every radius `R^a` with `0<a≤0.1`. -/
theorem packing_power_radius_seed_decay {R a ε : ℝ} (hR : 1 ≤ R)
    (ha : 0 < a) (haub : a ≤ 0.1) (hε : ε ≤ R ^ (-0.78 : ℝ)) :
    1 ≤ R ^ a ∧ ε ≤ (R ^ a) ^ (-7 : ℝ) := by
  refine ⟨Real.one_le_rpow hR ha.le, ?_⟩
  rw [← Real.rpow_mul (by linarith : 0 ≤ R)]
  exact hε.trans (Real.rpow_le_rpow_of_exponent_le hR (by linarith))

/-- One logarithmic factor budget controls every defect, drift, branch-size,
leakage and total-error condition, uniformly at the rounded endpoints. -/
theorem packing_scalar_guards_of_log {radius B r K lam D ε : ℝ}
    (hρ : 1 ≤ radius) (hB : 1 ≤ B) (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hscale : 100000000 * (Real.log B + Real.log r + 1) ≤ Real.log radius)
    (hlogK : 14000 * K ≤ Real.log radius)
    (hlam : B⁻¹ ≤ lam) (hD : 1 ≤ D) (hDub : D ≤ 2 * B)
    (hε0 : 0 ≤ ε) (hε : ε ≤ radius ^ (-7 : ℝ)) :
    PackingScalarGuards radius ε r K lam D := by
  have hρp : 0 < radius := by linarith
  have hBp : 0 < B := by linarith
  have hrp : 0 < r := by linarith
  obtain ⟨hc, hBpow, hrpow⟩ := compression_scale_factors hρ hB hr hscale
  have hlog : 20 ≤ Real.log radius := by
    have hb := Real.log_nonneg hB
    have hr' := Real.log_nonneg hr
    linarith
  have hconst (c : ℝ) (h : c ≤ 100000) : c ≤ radius ^ (0.001 : ℝ) := h.trans hc
  have hlamlow : radius ^ (-0.001 : ℝ) ≤ lam := by
    rw [Real.rpow_neg hρp.le]
    exact ((inv_le_inv₀ (Real.rpow_pos_of_pos hρp _) hBp).mpr hBpow).trans hlam
  have hlamp : 0 < lam := (Real.rpow_pos_of_pos hρp _).trans_le hlamlow
  have hlamK : lam ≤ K * lam := by nlinarith
  have hfloor : (⌊radius / 2⌋₊ : ℝ) ≤ radius :=
    (Nat.floor_le (by positivity : 0 ≤ radius / 2)).trans (by linarith)
  have hMe : (⌊radius / 2⌋₊ : ℝ) * ε ≤ radius ^ (-6 : ℝ) := by
    have h := mul_le_rpow_add hρp (Nat.cast_nonneg _) hε0
      (show (⌊radius / 2⌋₊ : ℝ) ≤ radius ^ (1 : ℝ) by simpa using hfloor) hε
    norm_num at h ⊢
    exact h
  have hsmall := negative_rpow_small hρ hc (by norm_num : (0.001 : ℝ) ≤ 6)
  have hcov : (⌊radius / 2⌋₊ : ℝ) * ε ≤ K * lam :=
    hMe.trans ((Real.rpow_le_rpow_of_exponent_le hρ (by norm_num : (-6 : ℝ) ≤ -0.001)).trans
      (hlamlow.trans hlamK))
  have hMe2 : (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 ≤ radius ^ (-12 : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (⌊radius / 2⌋₊ : ℝ) * ε) hMe 2
    rw [mul_pow, ← Real.rpow_natCast (radius ^ _) 2, ← Real.rpow_mul hρp.le] at h
    norm_num at h ⊢
    exact h
  have hquad : 2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 ≤ radius ^ (-7 : ℝ) := by
    have h := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : 0 ≤ (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2)
      (hconst 2 (by norm_num)) hMe2
    have h' : 2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 ≤
        radius ^ ((0.001 : ℝ) + -12) := by simpa only [mul_assoc] using h
    exact h'.trans (Real.rpow_le_rpow_of_exponent_le hρ (by norm_num))
  have he : 2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 + ε ≤ radius ^ (-6 : ℝ) := by
    have hsum : 2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 + ε ≤ 2 * radius ^ (-7 : ℝ) := by
      linarith
    have h := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 2)
      (Real.rpow_nonneg hρp.le _) (hconst 2 (by norm_num)) (le_refl (radius ^ (-7 : ℝ)))
    exact hsum.trans (h.trans (Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)))
  have heone : 2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 + ε ≤ 1 := by linarith
  have hdef : 2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 + ε ≤ D * lam / 8 := by
    have h := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 8)
      (by positivity : 0 ≤ 2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 + ε)
      (hconst 8 (by norm_num)) he
    have h' := h.trans ((Real.rpow_le_rpow_of_exponent_le hρ
      (by norm_num : (0.001 : ℝ) + -6 ≤ -0.001)).trans hlamlow)
    have hDl : lam ≤ D * lam := by nlinarith
    linarith
  let p := ⌈2 * Real.sqrt radius⌉₊ - 1
  have hsqrt1 : 1 ≤ Real.sqrt radius := by
    simpa using Real.sqrt_le_sqrt hρ
  have hceil1 : 1 ≤ ⌈2 * Real.sqrt radius⌉₊ := by
    apply Nat.one_le_ceil_iff.mpr
    linarith
  have hpcast : ((p + 1 : ℕ) : ℝ) = (⌈2 * Real.sqrt radius⌉₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hceil1
  have hpc : radius ^ (0.5 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by
    rw [hpcast, show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have h := Nat.le_ceil (2 * Real.sqrt radius)
    linarith [Real.sqrt_nonneg radius]
  have hplo : Real.sqrt radius ≤ (p : ℝ) := by
    have h := Nat.le_ceil (2 * Real.sqrt radius)
    have hp : (p : ℝ) + 1 = (⌈2 * Real.sqrt radius⌉₊ : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hpcast
    linarith
  have hstart : radius ^ (0.499 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) * K * lam := by
    have h := mul_le_mul hpc hlamlow (Real.rpow_nonneg hρp.le _) (by positivity)
    rw [← Real.rpow_add hρp] at h
    norm_num at h
    have hk := mul_le_mul_of_nonneg_left hlamK (by positivity : 0 ≤ ((p + 1 : ℕ) : ℝ))
    simp only [Nat.cast_add, Nat.cast_one] at hk
    rw [show (0.499 : ℝ) = 499 / 1000 by norm_num]
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using h.trans hk
  have hnoise : 1 ≤ ((p + 1 : ℕ) : ℝ) * K * lam :=
    (Real.one_le_rpow hρ (by norm_num)).trans hstart
  have hsize : 2 * r * (1 + (2 * (⌊radius / 2⌋₊ : ℝ) ^ 2 * ε ^ 2 + ε)) ≤
      9 * ((p + 1 : ℕ) : ℝ) * K * lam := by
    have h4r := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 4) hrp.le
      (hconst 4 (by norm_num)) hrpow
    have h := h4r.trans ((Real.rpow_le_rpow_of_exponent_le hρ
      (by norm_num : (0.001 : ℝ) + 0.001 ≤ 0.499)).trans hstart)
    nlinarith
  have htime : Real.sqrt (radius ^ (6 : ℕ)) = radius ^ (3 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hρp.le]
    norm_num
  let δ := 128 * Real.sqrt r / (lam ^ 2 * Real.sqrt (radius ^ (6 : ℕ)))
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hδ : δ ≤ radius ^ (-2.9 : ℝ) := by
    have hsqrtr : Real.sqrt r ≤ r := by
      have h := Real.sq_sqrt hrp.le
      nlinarith [Real.sqrt_nonneg r]
    have hnum := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 128) (Real.sqrt_nonneg r)
      (hconst 128 (by norm_num)) (hsqrtr.trans hrpow)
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
    have h := div_le_rpow_sub hρp (by positivity : 0 ≤ 128 * Real.sqrt r) hnum hden
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hρ (by norm_num))
  have hδsmall : δ ≤ 1 / 2 := by
    have h := negative_rpow_small hρ hc (by norm_num : (0.001 : ℝ) ≤ 2.9)
    linarith
  have hmoment : Real.sqrt (3 * D * (⌊radius / 2⌋₊ : ℝ)) ≤ radius ^ (0.6 : ℝ) := by
    have h6B := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 6) hBp.le
      (hconst 6 (by norm_num)) hBpow
    have h3D : 3 * D ≤ radius ^ (0.002 : ℝ) := by norm_num at h6B; linarith
    have h := mul_le_rpow_add hρp (by positivity : 0 ≤ 3 * D) (Nat.cast_nonneg _) h3D
      (show (⌊radius / 2⌋₊ : ℝ) ≤ radius ^ (1 : ℝ) by simpa using hfloor)
    apply Real.sqrt_le_iff.mpr
    refine ⟨Real.rpow_nonneg hρp.le _, ?_⟩
    rw [← Real.rpow_natCast (radius ^ _) 2, ← Real.rpow_mul hρp.le]
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hρ (by norm_num))
  have herror : 2 * δ * (⌊radius / 2⌋₊ : ℝ) *
      Real.sqrt (3 * D * (⌊radius / 2⌋₊ : ℝ)) ≤ 1 := by
    have h2δ := mul_le_rpow_add hρp (by norm_num : (0 : ℝ) ≤ 2) hδ0
      (hconst 2 (by norm_num)) hδ
    have h2δM := mul_le_rpow_add hρp (by positivity : 0 ≤ 2 * δ) (Nat.cast_nonneg _) h2δ
      (show (⌊radius / 2⌋₊ : ℝ) ≤ radius ^ (1 : ℝ) by simpa using hfloor)
    have h := mul_le_rpow_add hρp (by positivity : 0 ≤ 2 * δ * (⌊radius / 2⌋₊ : ℝ))
      (Real.sqrt_nonneg _) h2δM hmoment
    have hsmall' := negative_rpow_small hρ hc
      (by norm_num : (0.001 : ℝ) ≤ -((0.001 + -2.9 + 1) + 0.6))
    linarith
  refine ⟨hlog, hlogK, ?_, hplo, hcov, by linarith, hnoise, hsize, hdef, hδsmall, herror⟩
  calc (2 : ℝ) ≤ radius ^ (0.001 : ℝ) := hconst 2 (by norm_num)
    _ ≤ radius ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)
    _ = radius ^ (6 : ℕ) := Real.rpow_natCast _ _

/-- The manuscript logarithmic condition absorbs the generator-count bound and
the degree-proportional inverse norm budget at every allowed power radius. The
constant is absolute once the fixed norm-budget coefficient `C` is chosen. -/
theorem packing_manuscript_log_scale {R d r C K a : ℝ}
    (hR : 1 ≤ R) (hL : 1 ≤ Real.log R) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (ha : 0 < a) (haub : a ≤ 0.1)
    (hrub : r ≤ 10 * d * Real.log R)
    (hscale : 10000000000 * (C + K + Real.log (d * Real.log R) + 1) ≤ a * Real.log R) :
    100000000 * (Real.log (C * d) + Real.log r + 1) ≤ Real.log (R ^ a) ∧
      14000 * K ≤ Real.log (R ^ a) ∧
      100000000 * (Real.log d + 1) ≤ Real.log R := by
  have hRp : 0 < R := by linarith
  have hdp : 0 < d := by linarith
  have hCp : 0 < C := by linarith
  have hrp : 0 < r := by linarith
  have hdL : 1 ≤ d * Real.log R := by nlinarith
  have hH : 0 ≤ Real.log (d * Real.log R) := Real.log_nonneg hdL
  have hdub : d ≤ d * Real.log R := by nlinarith
  have hlogd : Real.log d ≤ Real.log (d * Real.log R) := Real.log_le_log hdp hdub
  have hlogC : Real.log C ≤ C - 1 := Real.log_le_sub_one_of_pos hCp
  have hlogr : Real.log r ≤ 9 + Real.log (d * Real.log R) := by
    have h := Real.log_le_log hrp hrub
    rw [show 10 * d * Real.log R = 10 * (d * Real.log R) by ring,
      Real.log_mul (by norm_num : (10 : ℝ) ≠ 0) (by positivity : d * Real.log R ≠ 0)] at h
    have h10 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    linarith
  rw [Real.log_rpow hRp]
  have hCd : Real.log (C * d) ≤ C - 1 + Real.log (d * Real.log R) := by
    rw [Real.log_mul hCp.ne' hdp.ne']
    linarith
  have haL : a * Real.log R ≤ Real.log R := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Every listed packing scalar input follows from the original seed decay and
one manuscript logarithmic condition, given a degree-proportional norm budget. -/
theorem packing_scalar_guards_at_manuscript_radius {R d r C K a lam D ε : ℝ}
    (hR : 1 ≤ R) (hL : 1 ≤ Real.log R) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (ha : 0 < a) (haub : a ≤ 0.1)
    (hrub : r ≤ 10 * d * Real.log R)
    (hscale : 10000000000 * (C + K + Real.log (d * Real.log R) + 1) ≤ a * Real.log R)
    (hlam : (C * d)⁻¹ ≤ lam) (hD : 1 ≤ D) (hDub : D ≤ 2 * (C * d))
    (hε0 : 0 ≤ ε) (hε : ε ≤ R ^ (-0.78 : ℝ)) :
    PackingScalarGuards (R ^ a) ε r K lam D := by
  obtain ⟨hρ, hdecay⟩ := packing_power_radius_seed_decay hR ha haub hε
  obtain ⟨hbudget, hlogK, _⟩ := packing_manuscript_log_scale
    hR hL hd hr hC hK ha haub hrub hscale
  exact packing_scalar_guards_of_log hρ (by nlinarith : 1 ≤ C * d) hr hK
    hbudget hlogK hlam hD hDub hε0 hdecay

end Vtlean.Finitary
