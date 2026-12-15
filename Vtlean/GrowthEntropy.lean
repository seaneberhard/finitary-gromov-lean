import Vtlean.RandomWalk
import Vtlean.Growth
import PFR.ForMathlib.Entropy.Measure

/-!
# The entropy bound `H_n ≤ log b(v, n)`

This file formalizes the comparison (used in Eberhard–Manners, Section 2, equation `(2.3)` and
around `(2.4)`) between the random walk's `n`-step entropy `H_n` and the ball-volume function
`b(v, n)`: since the `n`-step walk `X_n^v` is supported on the ball `B_Γ(v, n)`, its entropy is
at most `log b(v, n)` (entropy of a distribution is always at most the log of its support size).
-/

open scoped ENNReal ProbabilityTheory MeasureTheory

namespace Vtlean.VTGraph

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] (Γ : Vtlean.VTGraph V)

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The `n`-step walk from `v` is supported within the ball `B_Γ(v, n)`. -/
theorem support_walkPMF_subset_ball (n : ℕ) (v : V) :
    (Γ.walkPMF n v).support ⊆ Γ.ball v n := by
  induction n generalizing v with
  | zero =>
      show (PMF.pure v).support ⊆ Γ.ball v 0
      rw [PMF.support_pure]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      show Γ.toSimpleGraph.dist v w ≤ 0
      rw [hw, Γ.toSimpleGraph.dist_self]
  | succ n ih =>
      show ((Γ.walkPMF n v).bind Γ.stepPMF).support ⊆ Γ.ball v (n + 1)
      rw [PMF.support_bind]
      intro w hw
      rw [Set.mem_iUnion₂] at hw
      obtain ⟨u, hu, hw⟩ := hw
      have hu' : Γ.toSimpleGraph.dist v u ≤ n := ih v hu
      have hstepsub : (Γ.stepPMF u).support ⊆ (Γ.neighborFinset u : Set V) := by
        rw [stepPMF, PMF.support_ofFinset]
        exact Set.inter_subset_left
      have hadj : Γ.Adj u w := (Γ.mem_neighborFinset u w).mp (hstepsub hw)
      have hdist1 : Γ.toSimpleGraph.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      show Γ.toSimpleGraph.dist v w ≤ n + 1
      calc Γ.toSimpleGraph.dist v w ≤ Γ.toSimpleGraph.dist v u + Γ.toSimpleGraph.dist u w :=
            hadj.reachable.dist_triangle_right v
        _ ≤ n + 1 := by rw [hdist1]; omega

/-- The `0`-step entropy vanishes (the walk starts as a point mass at `v`). -/
theorem entropyAt_zero (v : V) : Γ.entropyAt 0 v = 0 := by
  show ProbabilityTheory.measureEntropy (Γ.walkPMF 0 v).toMeasure = 0
  show ProbabilityTheory.measureEntropy (PMF.pure v).toMeasure = 0
  rw [PMF.toMeasure_pure]
  exact ProbabilityTheory.measureEntropy_dirac v

/-- **Telescoping identity**: `H_n = ∑_{k=0}^{n-1} h(k)`. -/
theorem entropyAt_eq_sum (n : ℕ) (v : V) :
    Γ.entropyAt n v = ∑ k ∈ Finset.range n, Γ.incrementalEntropy k v := by
  induction n with
  | zero => rw [Γ.entropyAt_zero]; simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      show Γ.entropyAt (n + 1) v = Γ.entropyAt n v + (Γ.entropyAt (n + 1) v - Γ.entropyAt n v)
      ring

/-- **Eberhard–Manners, equation `(2.3)`**: the `n`-step entropy is at most `log b(v, n)`. -/
theorem entropyAt_le_log_b (n : ℕ) (v : V) : Γ.entropyAt n v ≤ Real.log (Γ.b v n) := by
  have hsub : (Γ.walkPMF n v).support ⊆ Γ.ball v n := Γ.support_walkPMF_subset_ball n v
  have hballfin : (Γ.ball v n).Finite := Γ.ball_finite v n
  set A : Finset V := hballfin.toFinset with hA_def
  have hAcard : A.card = Γ.b v n := by
    rw [hA_def, b, Set.ncard_eq_toFinset_card (Γ.ball v n) hballfin]
  have hAcompl : (Γ.walkPMF n v).toMeasure (↑A : Set V)ᶜ = 0 := by
    rw [(Γ.walkPMF n v).toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete,
      Set.disjoint_compl_right_iff_subset, hA_def, Set.Finite.coe_toFinset]
    exact hsub
  show ProbabilityTheory.measureEntropy (Γ.walkPMF n v).toMeasure ≤ Real.log (Γ.b v n)
  rw [← hAcard]
  exact ProbabilityTheory.measureEntropy_le_log_card_of_mem (Γ.walkPMF n v).toMeasure hAcompl

end Vtlean.VTGraph
