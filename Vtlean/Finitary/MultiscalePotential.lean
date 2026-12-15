import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rank-dependent budgets for the multiscale degree induction

These are scalar consequences of the displayed degree updates. Constructing
the group-theoretic multiscale reduction which supplies those updates is a
separate obligation.
-/

namespace Vtlean.Finitary

open scoped BigOperators

/-- The initial potential is `B = A_k * d` in the manuscript. -/
noncomputable def multiscaleBudget (θ K B D : ℝ) : ℝ := θ * D / (K * B)

theorem multiscaleBudget_mul {θ K B D : ℝ} (hB : B ≠ 0) :
    multiscaleBudget θ K B D * B = θ * D / K := by
  simp [multiscaleBudget, div_mul_eq_div_div, hB]

/-- Inflation of all coordinates consumes at most half of the selected drop. -/
theorem multiscale_potential_step {θ K B c D P P' : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hθc : θ ≤ c / 2) (hD : 0 ≤ D) (hP : P ≤ B)
    (hκ : multiscaleBudget θ K B D < 1)
    (hstep : P' ≤ (P - c * D / K) / (1 - multiscaleBudget θ K B D)) :
    P' ≤ P - c * D / (2 * K) := by
  let κ := multiscaleBudget θ K B D
  have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg hθ hD) (mul_pos hK hB).le
  have hκB : κ * B = θ * D / K := multiscaleBudget_mul hB.ne'
  have hκP : κ * P ≤ θ * D / K := by
    rw [← hκB]
    exact mul_le_mul_of_nonneg_left hP hκ0
  have hdrop : θ * D / K ≤ c * D / (2 * K) := by
    apply (div_le_div_iff₀ hK (by positivity : 0 < 2 * K)).mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ c - 2 * θ) hD]
  have hcD : 0 ≤ c * D / (2 * K) := by positivity
  apply hstep.trans
  apply (div_le_iff₀ (show 0 < 1 - κ by dsimp [κ]; linarith)).mpr
  have heq : c * D / K = 2 * (c * D / (2 * K)) := by ring
  change P - c * D / K ≤ (P - c * D / (2 * K)) * (1 - κ)
  rw [heq]
  nlinarith [mul_nonneg hκ0 hcD]

/-- Summing the actual coordinate updates removes exactly one rank-dependent
drop, irrespective of the selected coordinate. -/
theorem multiscale_sum_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q q' : ι → ℝ) (j : ι) {κ a : ℝ}
    (hstep : ∀ h, q' h ≤ (q h - if h = j then a else 0) / (1 - κ)) :
    ∑ h, q' h ≤ ((∑ h, q h) - a) / (1 - κ) := by
  calc
    ∑ h, q' h ≤ ∑ h, (q h - if h = j then a else 0) / (1 - κ) :=
      Finset.sum_le_sum fun h _ => hstep h
    _ = ((∑ h, q h) - a) / (1 - κ) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      simp

theorem multiscale_vector_potential_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q q' : ι → ℝ) (j : ι) {θ K B c D : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hθc : θ ≤ c / 2) (hD : 0 ≤ D) (hP : ∑ h, q h ≤ B)
    (hκ : multiscaleBudget θ K B D < 1)
    (hstep : ∀ h, q' h ≤
      (q h - if h = j then c * D / K else 0) / (1 - multiscaleBudget θ K B D)) :
    ∑ h, q' h ≤ (∑ h, q h) - c * D / (2 * K) :=
  multiscale_potential_step hK hB hc hθ hθc hD hP hκ
    (multiscale_sum_update q q' j hstep)

/-- The initial potential bound propagates from the update formula itself. -/
theorem multiscale_potential_telescope (P D : ℕ → ℝ) {θ K B c : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hθc : θ ≤ c / 2) (hP0 : P 0 ≤ B) (n : ℕ)
    (hD : ∀ i < n, 0 ≤ D i)
    (hκ : ∀ i < n, multiscaleBudget θ K B (D i) < 1)
    (hstep : ∀ i < n, P (i + 1) ≤
      (P i - c * D i / K) / (1 - multiscaleBudget θ K B (D i))) :
    P n + c / (2 * K) * ∑ i ∈ Finset.range n, D i ≤ B := by
  induction n with
  | zero => simpa using hP0
  | succ n ih =>
    have ih' := ih (fun i hi => hD i (Nat.lt_succ_of_lt hi))
      (fun i hi => hκ i (Nat.lt_succ_of_lt hi)) (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hsum : 0 ≤ ∑ i ∈ Finset.range n, D i :=
      Finset.sum_nonneg fun i hi => hD i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have hP : P n ≤ B := by
      have : 0 ≤ c / (2 * K) * ∑ i ∈ Finset.range n, D i := by positivity
      linarith
    have hs := multiscale_potential_step hK hB hc hθ hθc
      (hD n (Nat.lt_succ_self n)) hP (hκ n (Nat.lt_succ_self n))
      (hstep n (Nat.lt_succ_self n))
    rw [Finset.sum_range_succ]
    have heq : c * D n / (2 * K) = c / (2 * K) * D n := by ring
    rw [heq] at hs
    nlinarith

/-- A nonnegative terminal potential bounds the total rank spent. -/
theorem multiscale_rank_sum_bound (P D : ℕ → ℝ) {θ K B c : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hc : 0 < c) (hθ : 0 ≤ θ)
    (hθc : θ ≤ c / 2) (hP0 : P 0 ≤ B) (n : ℕ) (hPn : 0 ≤ P n)
    (hD : ∀ i < n, 0 ≤ D i)
    (hκ : ∀ i < n, multiscaleBudget θ K B (D i) < 1)
    (hstep : ∀ i < n, P (i + 1) ≤
      (P i - c * D i / K) / (1 - multiscaleBudget θ K B (D i))) :
    ∑ i ∈ Finset.range n, D i ≤ 2 * K * B / c := by
  have h := multiscale_potential_telescope P D hK hB hc.le hθ hθc hP0 n hD hκ hstep
  apply (le_div_iff₀ hc).mpr
  have h' : c / (2 * K) * ∑ i ∈ Finset.range n, D i ≤ B := by linarith
  have h'' := (div_le_iff₀ (show 0 < 2 * K by positivity)).mp
    (show (c * ∑ i ∈ Finset.range n, D i) / (2 * K) ≤ B by
      simpa only [div_mul_eq_mul_div] using h')
  nlinarith

/-- The total radius loss is independent of the number of windows and ranks. -/
theorem multiscale_budget_sum_bound (D : ℕ → ℝ) {θ K B c : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hθ : 0 ≤ θ) (n : ℕ)
    (hD : ∑ i ∈ Finset.range n, D i ≤ 2 * K * B / c) :
    ∑ i ∈ Finset.range n, multiscaleBudget θ K B (D i) ≤ 2 * θ / c := by
  simp only [multiscaleBudget]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  apply (div_le_iff₀ (mul_pos hK hB)).mpr
  have := mul_le_mul_of_nonneg_left hD hθ
  calc
    θ * ∑ i ∈ Finset.range n, D i ≤ θ * (2 * K * B / c) := this
    _ = 2 * θ / c * (K * B) := by ring

/-- Variable-budget Bernoulli estimate, with no assumption on the sum. -/
theorem multiscale_radius_factor_bounds (κ : ℕ → ℝ) (n : ℕ)
    (hκ : ∀ i < n, 0 ≤ κ i ∧ κ i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, κ i ≤ ∏ i ∈ Finset.range n, (1 - κ i) ∧
      ∏ i ∈ Finset.range n, (1 - κ i) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := ih (fun i hi => hκ i (Nat.lt_succ_of_lt hi))
    obtain ⟨hn0, hn1⟩ := hκ n (Nat.lt_succ_self n)
    have hp0 : 0 ≤ ∏ i ∈ Finset.range n, (1 - κ i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr
        (hκ i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).2
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    constructor <;> nlinarith

/-- Nonnegative potential and ranks at least one force finite termination. -/
theorem multiscale_stage_count (D : ℕ → ℝ) {K B c : ℝ} (n : ℕ)
    (hD : ∀ i < n, 1 ≤ D i)
    (hsum : ∑ i ∈ Finset.range n, D i ≤ 2 * K * B / c) :
    (n : ℝ) ≤ 2 * K * B / c := by
  calc
    (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ Finset.range n, D i :=
      Finset.sum_le_sum fun i hi => hD i (Finset.mem_range.mp hi)
    _ ≤ 2 * K * B / c := hsum

/-- The paper's `θ ≤ c/200` choice retains at least `99%` of every log radius. -/
theorem multiscale_radius_stability (κ : ℕ → ℝ) (n : ℕ)
    (hκ : ∀ i < n, 0 ≤ κ i ∧ κ i ≤ 1)
    (hsum : ∑ i ∈ Finset.range n, κ i ≤ 0.01) :
    0.99 ≤ ∏ i ∈ Finset.range n, (1 - κ i) ∧
      ∏ i ∈ Finset.range n, (1 - κ i) ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := multiscale_radius_factor_bounds κ n hκ
  exact ⟨by linarith, hhi⟩

theorem multiscale_outer_degree_stability {d u : ℝ}
    (hd : 0 ≤ d) (hu : 0.99 ≤ u) (hu1 : u ≤ 1) :
    d ≤ d / u ∧ d / u ≤ 1.03 * d := by
  have hup : 0 < u := by linarith
  constructor
  · apply (le_div_iff₀ hup).mpr
    nlinarith
  · apply (div_le_iff₀ hup).mpr
    nlinarith

/-- Successive real-radius updates multiply their exponent factors exactly. -/
theorem multiscale_radius_step {R : ℝ} (hR : 0 ≤ R) (κ : ℕ → ℝ) (n : ℕ) :
    (R ^ (∏ i ∈ Finset.range n, (1 - κ i))) ^ (1 - κ n) =
      R ^ (∏ i ∈ Finset.range (n + 1), (1 - κ i)) := by
  rw [← Real.rpow_mul hR, Finset.prod_range_succ]

/-- All resource bounds follow directly from the multiscale coordinate updates.
Only the terminal potential needs a lower bound for this finite-prefix result. -/
theorem multiscale_induction_control {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ → ι → ℝ) (j : ℕ → ι) (D : ℕ → ℝ) {θ K B c : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hc : 0 < c) (hθ : 0 ≤ θ)
    (hθc : θ ≤ c / 200) (hP0 : ∑ h, q 0 h ≤ B) (n : ℕ)
    (hPn : 0 ≤ ∑ h, q n h) (hD : ∀ i < n, 1 ≤ D i)
    (hκ : ∀ i < n, multiscaleBudget θ K B (D i) < 1)
    (hstep : ∀ i < n, ∀ h, q (i + 1) h ≤
      (q i h - if h = j i then c * D i / K else 0) /
        (1 - multiscaleBudget θ K B (D i))) :
    (∑ i ∈ Finset.range n, D i ≤ 2 * K * B / c) ∧
    (∑ i ∈ Finset.range n, multiscaleBudget θ K B (D i) ≤ 0.01) ∧
    (0.99 ≤ ∏ i ∈ Finset.range n, (1 - multiscaleBudget θ K B (D i))) ∧
    (∏ i ∈ Finset.range n, (1 - multiscaleBudget θ K B (D i)) ≤ 1) ∧
    (n : ℝ) ≤ 2 * K * B / c := by
  have hD0 : ∀ i < n, 0 ≤ D i := fun i hi => le_trans (by norm_num) (hD i hi)
  have hrank := multiscale_rank_sum_bound (fun i => ∑ h, q i h) D hK hB hc hθ
    (by linarith : θ ≤ c / 2) hP0 n hPn hD0 hκ
    (fun i hi => multiscale_sum_update (q i) (q (i + 1)) (j i) (hstep i hi))
  have hbudget := multiscale_budget_sum_bound D hK hB hθ n hrank
  have hsmall : 2 * θ / c ≤ 0.01 := (div_le_iff₀ hc).mpr (by linarith)
  have hbudget' := hbudget.trans hsmall
  have hκbounds : ∀ i < n,
      0 ≤ multiscaleBudget θ K B (D i) ∧ multiscaleBudget θ K B (D i) ≤ 1 := by
    intro i hi
    exact ⟨div_nonneg (mul_nonneg hθ (hD0 i hi)) (mul_pos hK hB).le, (hκ i hi).le⟩
  obtain ⟨hlo, hhi⟩ := multiscale_radius_stability
    (fun i => multiscaleBudget θ K B (D i)) n hκbounds hbudget'
  exact ⟨hrank, hbudget', hlo, hhi, multiscale_stage_count D n hD hrank⟩

/-- There cannot be an infinite sequence of admissible degree updates with
nonnegative potentials and ranks at least one. -/
theorem not_infinite_multiscale_updates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ → ι → ℝ) (j : ℕ → ι) (D : ℕ → ℝ) {θ K B c : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hc : 0 < c) (hθ : 0 ≤ θ)
    (hθc : θ ≤ c / 200) (hP0 : ∑ h, q 0 h ≤ B)
    (hP : ∀ n, 0 ≤ ∑ h, q n h) (hD : ∀ i, 1 ≤ D i)
    (hκ : ∀ i, multiscaleBudget θ K B (D i) < 1) :
    ¬ (∀ i h, q (i + 1) h ≤
      (q i h - if h = j i then c * D i / K else 0) /
        (1 - multiscaleBudget θ K B (D i))) := by
  intro hstep
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * B / c)
  have hcontrol := multiscale_induction_control q j D hK hB hc hθ hθc hP0 n
    (hP n) (fun i _ => hD i) (fun i _ => hκ i) (fun i _ => hstep i)
  exact (not_lt_of_ge hcontrol.2.2.2.2) hn

/-- The product bound gives the required logarithmic radius invariant. -/
theorem multiscale_log_radius_stability {R u : ℝ}
    (hR : 1 ≤ R) (hu : 0.99 ≤ u) (hu1 : u ≤ 1) :
    0.99 * Real.log R ≤ Real.log (R ^ u) ∧ Real.log (R ^ u) ≤ Real.log R := by
  rw [Real.log_rpow (by linarith : 0 < R)]
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  exact ⟨mul_le_mul_of_nonneg_right hu hlog,
    by simpa using mul_le_mul_of_nonneg_right hu1 hlog⟩

end Vtlean.Finitary
