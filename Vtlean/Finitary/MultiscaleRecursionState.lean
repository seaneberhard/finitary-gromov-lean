import Vtlean.Finitary.MultiscaleStatePotential

/-! # Cumulative resources in an actual multiscale recursion

The state records the exact accumulated rank and word budgets. Its potential
inequality is propagated by the checked coordinate update. Terminal actual ball
bounds supply nonnegativity, which closes all running scale invariants.
-/

namespace Vtlean.Finitary

open scoped BigOperators

/-- Scalar data of a constructed prefix with `t` successful reductions. -/
structure MultiscaleRecursionState (n : ℕ) (θ K B : ℝ) (t : ℕ) where
  degrees : ℕ → ℝ
  u : ℝ
  budget : ℝ
  rankSpent : ℝ
  u_pos : 0 < u
  u_max : u ≤ 1
  budget_nonneg : 0 ≤ budget
  rank_nonneg : 0 ≤ rankSpent
  rank_steps : (t : ℝ) ≤ rankSpent
  bernoulli : 1 - budget ≤ u
  budget_identity : budget * B = θ * rankSpent / K
  potential_bound : (∑ j : Fin n, degrees j) + rankSpent / (4864 * K) ≤ B

/-- The initial state uses the literal reciprocal inner coordinates. -/
noncomputable def MultiscaleRecursionState.initial (d θ K : ℝ) (n : ℕ) :
    MultiscaleRecursionState n θ K (multiscaleInitialPotentialFactor n * d) 0 where
  degrees := fun j => d / packingRadiusExponent j
  u := 1
  budget := 0
  rankSpent := 0
  u_pos := by norm_num
  u_max := le_rfl
  budget_nonneg := le_rfl
  rank_nonneg := le_rfl
  rank_steps := by norm_num
  bernoulli := by norm_num
  budget_identity := by simp
  potential_bound := by simpa using (multiscale_initial_potential d n).le

/-- Exact rank and budget accounting turns nonnegative terminal potential
into uniform running-state bounds and a finite stage bound. -/
theorem MultiscaleRecursionState.control {n t : ℕ} {θ K B : ℝ}
    (x : MultiscaleRecursionState n θ K B t) (hK : 0 < K) (hB : 0 < B)
    (hθ : 0 ≤ θ) (hθmax : θ ≤ 0.00000001)
    (hP : 0 ≤ ∑ j : Fin n, x.degrees j) :
    (∑ j : Fin n, x.degrees j ≤ B) ∧ x.rankSpent ≤ 4864 * K * B ∧
      x.budget ≤ 0.01 ∧ 0.99 ≤ x.u ∧ (t : ℝ) ≤ 4864 * K * B := by
  have hden : 0 < 4864 * K := by positivity
  have hspent : x.rankSpent / (4864 * K) ≤ B := by linarith [x.potential_bound]
  have hX : x.rankSpent ≤ 4864 * K * B := by
    have h := (div_le_iff₀ hden).mp hspent
    nlinarith
  have hword : x.budget * B ≤ 4864 * θ * B := by
    rw [x.budget_identity]
    calc
      _ ≤ θ * (4864 * K * B) / K :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hθ) hK.le
      _ = _ := by field_simp
  have hbudget : x.budget ≤ 0.01 := by
    have hcoef : 4864 * θ ≤ (0.01 : ℝ) := by linarith
    have h := mul_le_mul_of_nonneg_right hcoef hB.le
    nlinarith
  have hPmax : ∑ j : Fin n, x.degrees j ≤ B := by
    have hnonneg := div_nonneg x.rank_nonneg hden.le
    linarith [x.potential_bound]
  exact ⟨hPmax, hX, hbudget, by linarith [x.bernoulli], x.rank_steps.trans hX⟩

/-- Adjoining a genuine selected rank and its exact coordinate update
propagates every cumulative resource identity. No nonnegativity of the new
degrees is assumed; that follows from the new actual word-ball bounds. -/
noncomputable def MultiscaleRecursionState.advance {n t : ℕ} {θ K B : ℝ}
    (x : MultiscaleRecursionState n θ K B t) (i : Fin n) (D : ℝ)
    (hK : 0 < K) (hB : 0 < B) (hθ : 0 ≤ θ) (hθmax : θ ≤ 0.00000001)
    (hD : 1 ≤ D) (hκ : 0 ≤ multiscaleBudget θ K B D)
    (hκmax : multiscaleBudget θ K B D < 1) : MultiscaleRecursionState n θ K B (t + 1) := by
  let κ := multiscaleBudget θ K B D
  have hden : 0 < 4864 * K := by positivity
  have hP : ∑ j : Fin n, x.degrees j ≤ B := by
    have hnonneg := div_nonneg x.rank_nonneg hden.le
    linarith [x.potential_bound]
  have hdrop := multiscale_updated_potential_drop x.degrees i.isLt hK hB hθ hθmax
    (by linarith : 0 ≤ D) hP hκmax
  refine {
    degrees := multiscaleUpdatedDegree x.degrees i (D / (2432 * K)) κ
    u := x.u * (1 - κ)
    budget := x.budget + κ
    rankSpent := x.rankSpent + D
    u_pos := mul_pos x.u_pos (by dsimp only [κ]; linarith)
    u_max := ?_
    budget_nonneg := add_nonneg x.budget_nonneg hκ
    rank_nonneg := add_nonneg x.rank_nonneg (by linarith)
    rank_steps := ?_
    bernoulli := ?_
    budget_identity := ?_
    potential_bound := ?_ }
  · have h := mul_le_mul_of_nonneg_left (show 1 - κ ≤ 1 by dsimp only [κ]; linarith) x.u_pos.le
    have h' : x.u * (1 - κ) ≤ x.u := by simpa only [mul_one] using h
    exact h'.trans x.u_max
  · push_cast
    linarith [x.rank_steps]
  · have h := mul_nonneg hκ (show 0 ≤ 1 - x.u by linarith [x.u_max])
    nlinarith [x.bernoulli]
  · rw [add_mul, x.budget_identity]
    have hκB : κ * B = θ * D / K := multiscaleBudget_mul hB.ne'
    rw [hκB]
    ring
  · rw [add_div]
    change (∑ j : Fin n, multiscaleUpdatedDegree x.degrees i (D / (2432 * K)) κ j) +
      (x.rankSpent / (4864 * K) + D / (4864 * K)) ≤ B
    linarith [x.potential_bound]

end Vtlean.Finitary
