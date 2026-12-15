import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The harmonic sum dominates the log difference

A purely real-analytic fact used in `(2.4)` of Eberhard–Manners, Section 2:
`∑_{k=N}^{n-1} 1/k ≥ log n - log N` for `1 ≤ N ≤ n`.
-/

namespace Vtlean

private lemma log_succ_sub_log_le_inv (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + 1) - Real.log k ≤ 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hratio : Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (ne_of_gt hkpos)] at hratio
  have heq : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
  rwa [heq] at hratio

/-- The harmonic sum `∑_{k=N}^{n-1} 1/k` dominates `log n - log N`, for `1 ≤ N ≤ n`. -/
theorem harmonic_ge_log_diff {N : ℕ} (hN : 1 ≤ N) :
    ∀ n, N ≤ n → Real.log n - Real.log N ≤ ∑ k ∈ Finset.Ico N n, (1 : ℝ) / k := by
  intro n
  induction n with
  | zero =>
      intro hn
      omega
  | succ n ih =>
      intro hn
      rcases eq_or_lt_of_le hn with heq | hlt
      · rw [← heq]
        simp
      · have hNn : N ≤ n := by omega
        have hnpos : 1 ≤ n := le_trans hN hNn
        have hih := ih hNn
        rw [Finset.sum_Ico_succ_top hNn]
        have hstep : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / (n : ℝ) :=
          log_succ_sub_log_le_inv n hnpos
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith [hih, hstep]

/-- A shifted variant of `harmonic_ge_log_diff`, matching the summand `1/(k+1)`: the harmonic
sum `∑_{k=a}^{b-1} 1/(k+1)` dominates `log(b+1) - log(a+1)`, for `a ≤ b`. -/
theorem harmonic_shifted_ge_log_diff (a b : ℕ) (hab : a ≤ b) :
    Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1) ≤ ∑ k ∈ Finset.Ico a b, (1 : ℝ) / (k + 1) := by
  have hkey := harmonic_ge_log_diff (N := a + 1) (by omega) (b + 1) (by omega)
  have hcast1 : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2] at hkey
  have heq : ∑ k ∈ Finset.Ico a b, (1 : ℝ) / (k + 1)
      = ∑ m ∈ Finset.Ico (a + 1) (b + 1), (1 : ℝ) / m := by
    rw [Finset.sum_Ico_eq_sum_range (fun k => (1 : ℝ) / (k + 1)) a b,
      Finset.sum_Ico_eq_sum_range (fun m => (1 : ℝ) / m) (a + 1) (b + 1)]
    have hlen : b + 1 - (a + 1) = b - a := by omega
    rw [hlen]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    push_cast
    ring
  rw [heq]
  exact hkey

end Vtlean
