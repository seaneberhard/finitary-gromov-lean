import Vtlean.Finitary.WordBalls
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Quantitative cutoff width

At integer radius `R`, use width `m = R / (4*ℓ)`. Once `R ≥ 8*ℓ`,
the filter parameter is at most `256 * ℓ²/R²`.
-/

namespace Vtlean.Finitary

noncomputable def dyadicAnnuli (R d : ℝ) : ℕ := ⌈d * Real.log R / Real.log 2⌉₊

theorem dyadicAnnuli_pos {R d : ℝ} (hR : 1 < R) (hd : 0 < d) : 0 < dyadicAnnuli R d := by
  apply Nat.ceil_pos.mpr
  exact div_pos (mul_pos hd (Real.log_pos hR)) (Real.log_pos (by norm_num))

theorem polynomial_le_dyadic {R : ℝ} (hR : 0 < R) (d : ℝ) :
    R ^ d ≤ (2 : ℝ) ^ dyadicAnnuli R d := by
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hR d) (pow_pos (by norm_num) _)).mp
  rw [Real.log_rpow hR, Real.log_pow]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp (Nat.le_ceil _)

theorem dyadicAnnuli_le {R d : ℝ} (hR : 2 ≤ R) (hd : 1 ≤ d) :
    (dyadicAnnuli R d : ℝ) ≤ 2 * (d * Real.log R / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hprod := mul_le_mul_of_nonneg_right hd (hlog2.le.trans hlog)
  have ht : 1 ≤ d * Real.log R / Real.log 2 := (le_div_iff₀ hlog2).mpr (by nlinarith)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ d * Real.log R / Real.log 2 by linarith)
  change (⌈d * Real.log R / Real.log 2⌉₊ : ℝ) ≤ _
  linarith

theorem cutoff_width_bounds (R ℓ : ℕ) (hℓ : 0 < ℓ) (hR : 8 * ℓ ≤ R) :
    let m := R / (4 * ℓ)
    0 < m ∧ ℓ * m + ℓ * m ≤ R ∧ R ≤ 8 * ℓ * m := by
  intro m
  have hd : 0 < 4 * ℓ := by omega
  have hm : 0 < m := Nat.div_pos (by omega) hd
  have hlo := Nat.mul_div_le R (4 * ℓ)
  have hrem := Nat.mod_lt R hd
  have heq := Nat.mod_add_div R (4 * ℓ)
  have hm' : 4 * ℓ ≤ 4 * ℓ * m := Nat.le_mul_of_pos_right _ hm
  change 4 * ℓ * m ≤ R at hlo
  change R % (4 * ℓ) + 4 * ℓ * m = R at heq
  exact ⟨hm, by nlinarith, by nlinarith⟩

theorem cutoff_epsilon_le (R ℓ : ℕ) (hℓ : 0 < ℓ) (hR : 8 * ℓ ≤ R) :
    4 * (1 / ((R / (4 * ℓ) : ℕ) : ℝ)) ^ 2 ≤ 256 * (ℓ : ℝ) ^ 2 / (R : ℝ) ^ 2 := by
  obtain ⟨hm, _, hmul⟩ := cutoff_width_bounds R ℓ hℓ hR
  have hm' : (0 : ℝ) < (R / (4 * ℓ) : ℕ) := by exact_mod_cast hm
  have hR' : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hdiv : 1 / ((R / (4 * ℓ) : ℕ) : ℝ) ≤ 8 * (ℓ : ℝ) / R := by
    apply (div_le_div_iff₀ hm' hR').mpr
    simpa only [one_mul] using (show (R : ℝ) ≤ 8 * ℓ * (R / (4 * ℓ) : ℕ) by exact_mod_cast hmul)
  have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
  calc 4 * (1 / ((R / (4 * ℓ) : ℕ) : ℝ)) ^ 2 ≤ 4 * (8 * (ℓ : ℝ) / R) ^ 2 := by linarith
    _ = 256 * (ℓ : ℝ) ^ 2 / (R : ℝ) ^ 2 := by ring

/-- The advertised `O((d log R/R)²)` spectral parameter, with an explicit constant. -/
theorem cutoff_epsilon_polynomial_le (R : ℕ) (d : ℝ) (hR : 2 ≤ R) (hd : 1 ≤ d)
    (hscale : 8 * dyadicAnnuli R d ≤ R) :
    4 * (1 / ((R / (4 * dyadicAnnuli R d) : ℕ) : ℝ)) ^ 2 ≤
      (1024 / (Real.log 2) ^ 2) * (d * Real.log R / R) ^ 2 := by
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hℓ := dyadicAnnuli_pos (show (1 : ℝ) < R by linarith) (show 0 < d by linarith)
  apply (cutoff_epsilon_le R _ hℓ hscale).trans
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (dyadicAnnuli R d)) (dyadicAnnuli_le hR' hd) 2
  have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 256 / (R : ℝ) ^ 2 by positivity)
  convert hmul using 1 <;> ring

variable {G : Type*} [Group G] [DecidableEq G]

/-- The discrete hypotheses required by the regular seed follow from a single
ball-volume bound and nonexhaustion at the original radius. -/
theorem cutoff_scale_inputs (S : Finset G) (R ℓ : ℕ) (hℓ : 0 < ℓ) (hR : 8 * ℓ ≤ R)
    (hvol : (wordBall S R).card ≤ 2 ^ ℓ) (g : G) (hg : g ∉ wordBall S R) :
    let m := R / (4 * ℓ)
    0 < m ∧ (wordBall S (ℓ * m)).card ≤ 2 ^ ℓ ∧ g ∉ wordBall S (ℓ * m + ℓ * m) := by
  intro m
  obtain ⟨hm, hrad, _⟩ := cutoff_width_bounds R ℓ hℓ hR
  change ℓ * m + ℓ * m ≤ R at hrad
  refine ⟨hm, ?_, ?_⟩
  · exact (Finset.card_le_card (wordBall_mono S (show ℓ * m ≤ R by omega))).trans hvol
  · exact fun h => hg (wordBall_mono S hrad h)

end Vtlean.Finitary
