import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite numerical bootstrap to every exponent below two

An elementary error recurrence avoids computing the fixed point of the
bootstrap map or differentiating it. These are numerical results; the
growth-theoretic implication implementing one step remains separate.
-/

namespace Vtlean.Finitary

noncomputable def multiscaleExponentStep (k x : ℝ) : ℝ := 1 + x / (2 + x / k)

noncomputable def multiscaleExponent (k : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => multiscaleExponentStep k (multiscaleExponent k n)

theorem multiscaleExponentStep_bounds {k x : ℝ} (hk : 0 < k)
    (hx : 1 ≤ x) (hx2 : x ≤ 2) :
    1 ≤ multiscaleExponentStep k x ∧ multiscaleExponentStep k x < 2 := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < x / k := div_pos hx0 hk
  have hden : 0 < 2 + x / k := by linarith
  constructor
  · dsimp [multiscaleExponentStep]
    linarith [div_nonneg hx0.le hden.le]
  · dsimp [multiscaleExponentStep]
    have : x / (2 + x / k) < 1 := (div_lt_one hden).mpr (by linarith)
    linarith

/-- A half-contraction up to an additive `1/k` error. -/
theorem multiscaleExponentStep_error {k x : ℝ} (hk : 0 < k)
    (hx : 1 ≤ x) (hx2 : x ≤ 2) :
    2 - multiscaleExponentStep k x ≤ (2 - x) / 2 + 1 / k := by
  have hx0 : 0 ≤ x := by linarith
  have hu : 0 ≤ x / k := div_nonneg hx0 hk.le
  have hden : 0 < 2 + x / k := by linarith
  have hbase : 2 - multiscaleExponentStep k x ≤ (2 - x + x / k) / 2 := by
    have heq : 2 - multiscaleExponentStep k x = (2 - x + x / k) / (2 + x / k) := by
      dsimp [multiscaleExponentStep]
      field_simp
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hu2 : x / k ≤ 2 / k := div_le_div_of_nonneg_right hx2 hk.le
  have heq : 2 / k = 2 * (1 / k) := by ring
  rw [heq] at hu2
  linarith

theorem multiscaleExponent_bounds {k : ℝ} (hk : 0 < k) (n : ℕ) :
    1 ≤ multiscaleExponent k n ∧ multiscaleExponent k n < 2 := by
  induction n with
  | zero => norm_num [multiscaleExponent]
  | succ n ih => exact multiscaleExponentStep_bounds hk ih.1 ih.2.le

/-- An explicit finite error estimate sufficient for all exponents `2 - η`. -/
theorem multiscaleExponent_error {k : ℝ} (hk : 0 < k) (n : ℕ) :
    2 - multiscaleExponent k n ≤ 2 / k + (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp only [multiscaleExponent, pow_zero]
    have : 0 ≤ 2 / k := by positivity
    linarith
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := multiscaleExponent_bounds hk n
    have hs := multiscaleExponentStep_error hk hlo hhi.le
    change 2 - multiscaleExponentStep k (multiscaleExponent k n) ≤ _
    rw [pow_succ]
    have : 2 / k = 2 * (1 / k) := by ring
    rw [this] at ih ⊢
    linarith

theorem multiscaleExponent_ge_two_sub {k η : ℝ} (hk : 0 < k) (n : ℕ)
    (hwindow : 4 / k ≤ η) (hsteps : (1 / 2 : ℝ) ^ n ≤ η / 2) :
    2 - η ≤ multiscaleExponent k n := by
  have h := multiscaleExponent_error hk n
  have heq : 4 / k = 2 * (2 / k) := by ring
  rw [heq] at hwindow
  linarith

/-- Finite integer choices of the number of windows and bootstrap steps
reach every prescribed exponent below two. -/
theorem exists_multiscaleExponent_ge_two_sub {η : ℝ} (hη : 0 < η) :
    ∃ k n : ℕ, 1 ≤ k ∧ 2 - η ≤ multiscaleExponent k n := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / η)
  have hk0 : (0 : ℝ) < k := lt_trans (div_pos (by norm_num) hη) hk
  have hk1 : 1 ≤ k := by exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hk0.ne')
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < η / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨k, n, hk1, multiscaleExponent_ge_two_sub hk0 n ?_ hn.le⟩
  apply (div_le_iff₀ hk0).mpr
  have := (div_lt_iff₀ hη).mp hk
  nlinarith

/-- The exponent map agrees with the inversion of the induction scale power. -/
theorem multiscaleExponentStep_eq_scale {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    multiscaleExponentStep k x = 1 + 1 / (2 / x + 1 / k) := by
  dsimp [multiscaleExponentStep]
  field_simp

end Vtlean.Finitary
