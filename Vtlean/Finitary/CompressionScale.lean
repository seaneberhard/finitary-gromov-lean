import Vtlean.Finitary.SeedScale

/-! # Explicit numerical scales for covariance compression -/

namespace Vtlean.Finitary

/-- A single logarithmic hypothesis absorbs the degree, generator count, and constants. -/
theorem compression_scale_factors {R d r : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hscale : 100000000 * (Real.log d + Real.log r + 1) ≤ Real.log R) :
    100000 ≤ R ^ (0.001 : ℝ) ∧ d ≤ R ^ (0.001 : ℝ) ∧ r ≤ R ^ (0.001 : ℝ) := by
  have hRp : 0 < R := by linarith
  have hld := Real.log_nonneg hd
  have hlr := Real.log_nonneg hr
  have hlR : 100000000 ≤ Real.log R := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hRp]
    have := Real.add_one_le_exp (Real.log R * 0.001)
    linarith
  · apply (Real.log_le_log_iff (by linarith : 0 < d) (Real.rpow_pos_of_pos hRp _)).mp
    rw [Real.log_rpow hRp]
    linarith
  · apply (Real.log_le_log_iff (by linarith : 0 < r) (Real.rpow_pos_of_pos hRp _)).mp
    rw [Real.log_rpow hRp]
    linarith

/-- Product bounds can be accumulated by adding real exponents. -/
theorem mul_le_rpow_add {R a b x y : ℝ} (hR : 0 < R) (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : x ≤ R ^ a) (hyb : y ≤ R ^ b) : x * y ≤ R ^ (a + b) := by
  rw [Real.rpow_add hR]
  exact mul_le_mul hxa hyb hy (Real.rpow_nonneg hR.le _)

/-- Divide a nonnegative power bound by a lower power bound. -/
theorem div_le_rpow_sub {R a b x y : ℝ} (hR : 0 < R) (hx : 0 ≤ x)
    (hxa : x ≤ R ^ a) (hyb : R ^ b ≤ y) : x / y ≤ R ^ (a - b) := by
  rw [Real.rpow_sub hR]
  exact div_le_div₀ (hx.trans hxa) hxa (Real.rpow_pos_of_pos hR _) hyb

/-- The tiny negative powers used below are uniformly smaller than a fixed constant. -/
theorem negative_rpow_small {R a : ℝ} (hR : 1 ≤ R)
    (hc : 100000 ≤ R ^ (0.001 : ℝ)) (ha : 0.001 ≤ a) :
    R ^ (-a) ≤ 1 / 100000 := by
  have hb := hc.trans (Real.rpow_le_rpow_of_exponent_le hR ha)
  rw [Real.rpow_neg (by linarith : 0 ≤ R)]
  simpa only [one_div] using (inv_le_inv₀ (by linarith : 0 < R ^ a) (by norm_num : (0 : ℝ) < 100000)).mpr hb

/-- Effective entropy rank is bounded by a small power of the original radius. -/
theorem entropy_rank_le_rpow {R d η : ℝ} (hR : 1 ≤ R)
    (hc : 100000 ≤ R ^ (0.001 : ℝ)) (hd : 0 ≤ d) (hdR : d ≤ R ^ (0.001 : ℝ))
    (hη : η ≤ 40 * d) : η ≤ R ^ (0.002 : ℝ) := by
  have h40 : (40 : ℝ) ≤ R ^ (0.001 : ℝ) := by linarith
  have h := mul_le_rpow_add (by linarith : 0 < R) (by norm_num : (0 : ℝ) ≤ 40) hd h40 hdR
  norm_num at h ⊢
  exact hη.trans h

/-- The separated good time supplies the required small entropy increment. -/
theorem entropy_small_of_log_scale {R d r N h : ℝ} (hR : 1 ≤ R)
    (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hscale : 100000000 * (Real.log d + Real.log r + 1) ≤ Real.log R)
    (hN : R ^ (0.6 : ℝ) ≤ N) (hgood : N * h ≤ 40 * d) : r * h ≤ 1 / 2 := by
  obtain ⟨hc, hdR, hrR⟩ := compression_scale_factors hR hd hr hscale
  have hRp : 0 < R := by linarith
  have hrd := mul_le_rpow_add hRp (by linarith : 0 ≤ r) (by linarith : 0 ≤ d) hrR hdR
  have h80 := mul_le_rpow_add hRp (by norm_num : (0 : ℝ) ≤ 80)
    (mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ d))
    (show (80 : ℝ) ≤ R ^ (0.001 : ℝ) by linarith) hrd
  have hsep : 80 * r * d ≤ N := by
    calc _ = 80 * (r * d) := by ring
      _ ≤ R ^ (0.001 + (0.001 + 0.001) : ℝ) := h80
      _ ≤ R ^ (0.6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
      _ ≤ N := hN
  have hNp : 0 < N := (Real.rpow_pos_of_pos hRp _).trans_le hN
  have hm := mul_le_mul_of_nonneg_left hgood (show 0 ≤ r by linarith)
  nlinarith

/-- The constructed projection's leakage parameter has the advertised decay. -/
theorem compression_leakage_le_rpow {R d r N η : ℝ} (hR : 1 ≤ R)
    (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hscale : 100000000 * (Real.log d + Real.log r + 1) ≤ Real.log R)
    (hN : R ^ (0.6 : ℝ) ≤ N) (hη0 : 0 ≤ η) (hη : η ≤ 40 * d) :
    Real.sqrt (r * (32 * (1000 * η) ^ 4 / N)) ≤ R ^ (-0.25 : ℝ) := by
  obtain ⟨hc, hdR, hrR⟩ := compression_scale_factors hR hd hr hscale
  have hRp : 0 < R := by linarith
  have hηR := entropy_rank_le_rpow hR hc (by linarith) hdR hη
  have h1000 := mul_le_rpow_add hRp (by norm_num : (0 : ℝ) ≤ 1000) hη0
    (show (1000 : ℝ) ≤ R ^ (0.001 : ℝ) by linarith) hηR
  have hpow : (1000 * η) ^ 4 ≤ R ^ (0.012 : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1000 * η) h1000 4
    rw [← Real.rpow_natCast (R ^ _) _, ← Real.rpow_mul hRp.le] at h
    norm_num at h ⊢
    exact h
  have h32 := mul_le_rpow_add hRp (by norm_num : (0 : ℝ) ≤ 32)
    (by positivity : 0 ≤ (1000 * η) ^ 4)
    (show (32 : ℝ) ≤ R ^ (0.001 : ℝ) by linarith) hpow
  have hnum := mul_le_rpow_add hRp (by linarith : 0 ≤ r)
    (by positivity : 0 ≤ 32 * (1000 * η) ^ 4) hrR h32
  have hquot := div_le_rpow_sub hRp (by positivity : 0 ≤ r * (32 * (1000 * η) ^ 4)) hnum hN
  apply Real.sqrt_le_iff.mpr
  refine ⟨Real.rpow_nonneg hRp.le _, ?_⟩
  rw [← Real.rpow_natCast (R ^ _) 2, ← Real.rpow_mul hRp.le]
  calc r * (32 * (1000 * η) ^ 4 / N) = r * (32 * (1000 * η) ^ 4) / N := by ring
    _ ≤ R ^ (0.001 + (0.001 + 0.012) - 0.6 : ℝ) := hquot
    _ ≤ R ^ ((-0.25 : ℝ) * 2) := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)

/-- The actual effective-rank upper bound is small enough for spectral compression. -/
theorem compression_shift_small_of_log_scale {R d r N η ε θ : ℝ} (hR : 1 ≤ R)
    (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hscale : 100000000 * (Real.log d + Real.log r + 1) ≤ Real.log R)
    (hNlo : R ^ (0.6 : ℝ) ≤ N) (hNhi : N ≤ R ^ (0.65 : ℝ))
    (hη0 : 0 ≤ η) (hη : η ≤ 40 * d) (hε0 : 0 ≤ ε) (hε : ε ≤ R ^ (-0.78 : ℝ))
    (hθ : θ ≤ Real.sqrt (2 * r / N) + 2 * N * ε + 4 * N ^ 2 * ε ^ 2) :
    θ * η ≤ 1 / 1000 := by
  obtain ⟨hc, hdR, hrR⟩ := compression_scale_factors hR hd hr hscale
  have hRp : 0 < R := by linarith
  have hNp : 0 < N := (Real.rpow_pos_of_pos hRp _).trans_le hNlo
  have hηR := entropy_rank_le_rpow hR hc (by linarith) hdR hη
  have h2r := mul_le_rpow_add hRp (by norm_num : (0 : ℝ) ≤ 2)
    (by linarith : 0 ≤ r) (show (2 : ℝ) ≤ R ^ (0.001 : ℝ) by linarith) hrR
  have hratio := div_le_rpow_sub hRp (by positivity : 0 ≤ 2 * r) h2r hNlo
  have hsqrt : Real.sqrt (2 * r / N) ≤ R ^ (-0.1 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Real.rpow_nonneg hRp.le _, ?_⟩
    rw [← Real.rpow_natCast (R ^ _) 2, ← Real.rpow_mul hRp.le]
    exact hratio.trans (Real.rpow_le_rpow_of_exponent_le hR (by norm_num))
  have hNE : N * ε ≤ R ^ (-0.13 : ℝ) := by
    have h := mul_le_rpow_add hRp hNp.le hε0 hNhi hε
    norm_num at h ⊢
    exact h
  have hNE0 : 0 ≤ N * ε := mul_nonneg hNp.le hε0
  have hlinear : 2 * N * ε ≤ R ^ (-0.1 : ℝ) := by
    have h := mul_le_rpow_add hRp (by norm_num : (0 : ℝ) ≤ 2) hNE0
      (show (2 : ℝ) ≤ R ^ (0.001 : ℝ) by linarith) hNE
    calc _ = 2 * (N * ε) := by ring
      _ ≤ R ^ (0.001 + -0.13 : ℝ) := h
      _ ≤ R ^ (-0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hNEsq : (N * ε) ^ 2 ≤ R ^ (-0.26 : ℝ) := by
    have h := pow_le_pow_left₀ hNE0 hNE 2
    rw [← Real.rpow_natCast (R ^ _) _, ← Real.rpow_mul hRp.le] at h
    norm_num at h ⊢
    exact h
  have hquadratic : 4 * N ^ 2 * ε ^ 2 ≤ R ^ (-0.1 : ℝ) := by
    have h := mul_le_rpow_add hRp (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (N * ε))
      (show (4 : ℝ) ≤ R ^ (0.001 : ℝ) by linarith) hNEsq
    calc _ = 4 * (N * ε) ^ 2 := by ring
      _ ≤ R ^ (0.001 + -0.26 : ℝ) := h
      _ ≤ R ^ (-0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hθ' : θ ≤ 3 * R ^ (-0.1 : ℝ) := by linarith
  have hprod := mul_le_mul hθ' hηR hη0 (by positivity : 0 ≤ 3 * R ^ (-0.1 : ℝ))
  have hid : 3 * R ^ (-0.1 : ℝ) * R ^ (0.002 : ℝ) = 3 * R ^ (-0.098 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hRp]
    norm_num
  rw [hid] at hprod
  have hsmall := negative_rpow_small hR hc (by norm_num : (0.001 : ℝ) ≤ 0.098)
  linarith

/-- Leakage and seed decay imply both variance/range conditions uniformly up to `R^0.2`. -/
theorem range_conditions_of_power_bounds {R L δ v : ℝ} (hR : 1 ≤ R)
    (hc : 100000 ≤ R ^ (0.001 : ℝ)) (hL : 0 ≤ L) (hLhi : L ≤ R ^ (0.2 : ℝ))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ R ^ (-0.25 : ℝ)) (hv0 : 0 ≤ v) (hv : v ≤ R ^ (-0.78 : ℝ)) :
    2 * (⌊L⌋₊ : ℝ) * δ + v ≤ 1 / 10 ∧ (⌊L⌋₊ : ℝ) * v ≤ 1 / 60 := by
  have hRp : 0 < R := by linarith
  have hf := (Nat.floor_le hL).trans hLhi
  have hmove : (⌊L⌋₊ : ℝ) * δ ≤ R ^ (-0.05 : ℝ) := by
    have h := mul_le_rpow_add hRp (Nat.cast_nonneg _) hδ0 hf hδ
    norm_num at h ⊢
    exact h
  have hvar : (⌊L⌋₊ : ℝ) * v ≤ R ^ (-0.58 : ℝ) := by
    have h := mul_le_rpow_add hRp (Nat.cast_nonneg _) hv0 hf hv
    norm_num at h ⊢
    exact h
  have hsmall1 := negative_rpow_small hR hc (by norm_num : (0.001 : ℝ) ≤ 0.05)
  have hsmall2 := negative_rpow_small hR hc (by norm_num : (0.001 : ℝ) ≤ 0.78)
  have hsmall3 := negative_rpow_small hR hc (by norm_num : (0.001 : ℝ) ≤ 0.58)
  constructor <;> nlinarith

end Vtlean.Finitary
