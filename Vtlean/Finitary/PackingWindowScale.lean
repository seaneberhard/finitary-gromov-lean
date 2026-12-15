import Vtlean.Finitary.EntropySummation
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Real-radius endpoints and absorption of the packing constants -/

namespace Vtlean.Finitary

/-- The manuscript's rounded interval has logarithmic length. The increment
index begins one before the first terminal time, so the lower endpoint is
`ceil (2 sqrt ρ) - 1`. -/
theorem packing_window_log_gap {ρ : ℝ} (hρ : 1 ≤ ρ) (hlog : 20 ≤ Real.log ρ) :
    let p := ⌈2 * Real.sqrt ρ⌉₊ - 1
    let M := ⌊ρ / 2⌋₊
    2 ≤ p ∧ p < M ∧ (M : ℝ) ≤ ρ / 2 ∧
      (1 / 4 : ℝ) * Real.log ρ ≤
        Real.log ((M : ℝ) + 1) - Real.log ((p : ℝ) + 1) := by
  let p := ⌈2 * Real.sqrt ρ⌉₊ - 1
  let M := ⌊ρ / 2⌋₊
  have hρp : 0 < ρ := by linarith
  have hρlarge : 21 ≤ ρ := by linarith [Real.log_le_sub_one_of_pos hρp]
  have hsqrt : 4 ≤ Real.sqrt ρ := by
    have hs := Real.sq_sqrt hρp.le
    nlinarith [Real.sqrt_nonneg ρ]
  have hceil : 3 ≤ ⌈2 * Real.sqrt ρ⌉₊ := by
    apply Nat.add_one_le_ceil_iff.mpr
    norm_num
    linarith
  have hp : 2 ≤ p := by dsimp only [p]; omega
  have hpc : (p : ℝ) + 1 = (⌈2 * Real.sqrt ρ⌉₊ : ℝ) := by
    have hh : p + 1 = ⌈2 * Real.sqrt ρ⌉₊ := Nat.sub_add_cancel (by omega)
    exact_mod_cast hh
  have hpupper : (p : ℝ) + 1 ≤ 3 * Real.sqrt ρ := by
    rw [hpc]
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.sqrt ρ)
    linarith
  have hla := Real.log_le_log (by positivity : 0 < (p : ℝ) + 1) hpupper
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.sqrt_pos.mpr hρp).ne',
    Real.log_sqrt hρp.le] at hla
  have hlb := Real.log_le_log (by positivity : 0 < ρ / 2)
    (Nat.lt_floor_add_one (ρ / 2)).le
  rw [Real.log_div hρp.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlb
  have hgap : (1 / 4 : ℝ) * Real.log ρ ≤
      Real.log ((M : ℝ) + 1) - Real.log ((p : ℝ) + 1) := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    change Real.log ρ - Real.log 2 ≤ Real.log ((M : ℝ) + 1) at hlb
    linarith
  have hpM : p < M := by
    by_contra h
    have hMp : M ≤ p := Nat.le_of_not_gt h
    have hle := Real.log_le_log (by positivity : 0 < (M : ℝ) + 1)
      (show (M : ℝ) + 1 ≤ (p : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hMp 1)
    linarith
  exact ⟨hp, hpM, Nat.floor_le (by positivity : 0 ≤ ρ / 2), hgap⟩

/-- Absorb the summed entropy error and radius-three covering constant to
obtain the manuscript's power form from the explicit exponential count. -/
theorem packing_card_rpow_of_entropy_bound {ρ D K E N : ℝ}
    (hρ : 1 ≤ ρ) (hlog : 20 ≤ Real.log ρ) (hD : 1 ≤ D) (hK : 0 < K)
    (hscale : 14000 * K ≤ Real.log ρ) (hE : E ≤ 1)
    (hcard : Real.exp (D / (304 * K) *
      (Real.log ((⌊ρ / 2⌋₊ : ℝ) + 1) - Real.log (((⌈2 * Real.sqrt ρ⌉₊ - 1 : ℕ) : ℝ) + 1)) -
        E - 9 / 2) ≤ N) :
    ρ ^ (D / (2432 * K)) ≤ N := by
  have hρp : 0 < ρ := by linarith
  have hgap := (packing_window_log_gap hρ hlog).2.2.2
  have hmain := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ D / (304 * K))
  have heq : D / (304 * K) * ((1 / 4 : ℝ) * Real.log ρ) =
      2 * (D / (2432 * K) * Real.log ρ) := by field_simp; ring
  rw [heq] at hmain
  have hscaleD : 14000 * K ≤ D * Real.log ρ := by
    have h := mul_le_mul_of_nonneg_right hD (Real.log_nonneg hρ)
    linarith
  have habs : (11 / 2 : ℝ) ≤ D / (2432 * K) * Real.log ρ := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2432 * K)).mpr
    nlinarith
  have harg : D / (2432 * K) * Real.log ρ ≤ D / (304 * K) *
      (Real.log ((⌊ρ / 2⌋₊ : ℝ) + 1) - Real.log (((⌈2 * Real.sqrt ρ⌉₊ - 1 : ℕ) : ℝ) + 1)) -
        E - 9 / 2 := by linarith
  rw [Real.rpow_def_of_pos hρp]
  exact (Real.exp_le_exp.mpr (by simpa only [mul_comm] using harg)).trans hcard

end Vtlean.Finitary
