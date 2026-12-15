import Vtlean.GrowthEntropy
import Vtlean.JointEntropy
import Vtlean.HarmonicSumLog
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A finite-window good entropy time

The scalar argument needs nonnegative increments, but not their monotonicity.
The graph corollary uses the project's convention `incrementalEntropy k = H(k+1)-H(k)`;
the manuscript's time is consequently `n = k+1`.
-/

namespace Vtlean.Finitary

/-- Weighted pigeonhole in a finite window, with an explicit logarithmic denominator. -/
theorem exists_good_time_of_sum_le (h : ℕ → ℝ) {a b N : ℕ} {C : ℝ}
    (hnonneg : ∀ k, 0 ≤ h k) (hab : a < b) (hbN : b ≤ N) (hC : 0 ≤ C)
    (hsum : ∑ k ∈ Finset.range N, h k ≤
      C * (Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1))) :
    ∃ k ∈ Finset.Ico a b, ((k : ℝ) + 1) * h k ≤ C := by
  by_contra! hbad
  have hstrict : C * ∑ k ∈ Finset.Ico a b, (1 : ℝ) / (k + 1) <
      ∑ k ∈ Finset.Ico a b, h k := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.mpr hab)
    intro k hk
    rw [mul_one_div]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)).mpr (by
      simpa [mul_comm] using hbad k hk)
  have hsub : ∑ k ∈ Finset.Ico a b, h k ≤ ∑ k ∈ Finset.range N, h k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hbN)
    · intro k _ _; exact hnonneg k
  have hharm := mul_le_mul_of_nonneg_left
    (harmonic_shifted_ge_log_diff a b hab.le) hC
  linarith

/-- Real-radius version with the manuscript's constants. `N` may be any time at least
`floor (R^0.65)` at which the entropy budget is known. -/
theorem exists_good_time (h : ℕ → ℝ) {R d : ℝ} {N : ℕ}
    (hR : 1 ≤ R) (hlog : 40 ≤ Real.log R) (hd : 0 ≤ d)
    (hnonneg : ∀ k, 0 ≤ h k) (hN : ⌊R ^ (0.65 : ℝ)⌋₊ ≤ N)
    (hsum : ∑ k ∈ Finset.range N, h k ≤ d * Real.log R) :
    ∃ n : ℕ, R ^ (0.6 : ℝ) < n ∧ (n : ℝ) ≤ R ^ (0.65 : ℝ) ∧
      (n : ℝ) * h (n - 1) ≤ 40 * d := by
  let a := ⌊R ^ (0.6 : ℝ)⌋₊
  let b := ⌊R ^ (0.65 : ℝ)⌋₊
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ha1 : 1 ≤ R ^ (0.6 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hapos : 0 < (a : ℝ) + 1 := by positivity
  have hbpos : 0 < (b : ℝ) + 1 := by positivity
  have hla : Real.log ((a : ℝ) + 1) ≤ 0.6 * Real.log R + 1 := by
    have hle : (a : ℝ) + 1 ≤ 2 * R ^ (0.6 : ℝ) := by
      have hf := Nat.floor_le (Real.rpow_nonneg hRp.le (0.6 : ℝ))
      dsimp [a]; linarith
    have hl := Real.log_le_log hapos hle
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hRp _)),
      Real.log_rpow hRp] at hl
    have htwo : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hlb : 0.65 * Real.log R ≤ Real.log ((b : ℝ) + 1) := by
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hRp (0.65 : ℝ))
      (Nat.lt_floor_add_one (R ^ (0.65 : ℝ))).le
    rwa [Real.log_rpow hRp] at hl
  have hgap : 0.025 * Real.log R ≤
      Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1) := by linarith
  have hab : a < b := by
    by_contra! h
    have hle : (b : ℝ) + 1 ≤ (a : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
    have hl := Real.log_le_log hbpos hle
    linarith
  have hbudget : ∑ k ∈ Finset.range N, h k ≤
      (40 * d) * (Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1)) := by
    have hm := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 40 * d by positivity)
    nlinarith
  obtain ⟨k, hk, hgood⟩ := exists_good_time_of_sum_le h hnonneg hab hN
    (show 0 ≤ 40 * d by positivity) hbudget
  obtain ⟨hak, hkb⟩ := Finset.mem_Ico.mp hk
  refine ⟨k + 1, ?_, ?_, ?_⟩
  · have hlt := Nat.lt_floor_add_one (R ^ (0.6 : ℝ))
    have hle : (a : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hak 1
    push_cast; exact hlt.trans_le hle
  · have hle : ((k + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hkb
    exact hle.trans (Nat.floor_le (Real.rpow_nonneg hRp.le _))
  · simpa using hgood

end Vtlean.Finitary

namespace Vtlean.VTGraph

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] (Γ : Vtlean.VTGraph V)

/-- The manuscript's good-time lemma for the existing weighted vertex-transitive graph
interface, including the entropy-increment index shift. No Cayley bridge is assumed. -/
theorem exists_good_entropy_time (v : V) {R d : ℝ}
    (hR : 1 ≤ R) (hlog : 40 ≤ Real.log R) (hd : 0 ≤ d)
    (hgrowth : (Γ.b v ⌊R⌋₊ : ℝ) ≤ R ^ d) :
    ∃ n : ℕ, R ^ (0.6 : ℝ) < n ∧ (n : ℝ) ≤ R ^ (0.65 : ℝ) ∧
      (n : ℝ) * Γ.incrementalEntropy (n - 1) v ≤ 40 * d := by
  apply Finitary.exists_good_time (fun k => Γ.incrementalEntropy k v) hR hlog hd
    (fun k => Γ.incrementalEntropy_nonneg k v)
    (Nat.floor_mono (by
      simpa using Real.rpow_le_rpow_of_exponent_le hR
        (by norm_num : (0.65 : ℝ) ≤ 1)))
  rw [← Γ.entropyAt_eq_sum]
  have hbpos : (0 : ℝ) < Γ.b v ⌊R⌋₊ := by
    have hmem : v ∈ Γ.ball v ⌊R⌋₊ := by
      show Γ.toSimpleGraph.dist v v ≤ ⌊R⌋₊
      simp
    have hcard : 1 ≤ Γ.b v ⌊R⌋₊ := by
      calc 1 = ({v} : Set V).ncard := by simp
        _ ≤ Γ.b v ⌊R⌋₊ := Set.ncard_le_ncard
          (Set.singleton_subset_iff.mpr hmem) (Γ.ball_finite v ⌊R⌋₊)
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hcard)
  have hl := Real.log_le_log hbpos hgrowth
  rw [Real.log_rpow (lt_of_lt_of_le zero_lt_one hR)] at hl
  exact (Γ.entropyAt_le_log_b _ v).trans hl

end Vtlean.VTGraph
