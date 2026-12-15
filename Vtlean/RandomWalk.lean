import Vtlean.WeightedGraph
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import PFR.ForMathlib.Entropy.Basic

/-!
# The random walk on a `VTGraph`, and its entropy

This file formalizes Eberhard–Manners, Section 2: the nearest-neighbour random walk
`X_0^v, X_1^v, X_2^v, …` on `Γ` based at `v` and associated with `ν`, its `n`-step law
`μ_n^v`, the entropy `H_n = H(μ_n^v)` (independent of the basepoint `v` by
vertex-transitivity), and the incremental entropy `h(n) = H_n - H_{n-1}`.

## Main definitions

* `Vtlean.VTGraph.stepPMF`: the one-step transition distribution at `v`, with `stepPMF v w`
  the probability `ν(v, w)` of moving from `v` to `w`.
* `Vtlean.VTGraph.walkPMF`: the `n`-step marginal law `μ_n^v` of the random walk from `v`.
* `Vtlean.VTGraph.entropyAt`: the entropy `H_n = H(μ_n^v)` (of the `n`-step law).
* `Vtlean.VTGraph.incrementalEntropy`: the incremental entropy `h(n) = H_n - H_{n-1}`.
-/

open scoped ENNReal ProbabilityTheory

namespace Vtlean.VTGraph

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] (Γ : Vtlean.VTGraph V)

/-- The one-step transition distribution of the random walk on `Γ` at `v`: move to `w` with
probability `ν(v, w)`. -/
noncomputable def stepPMF (v : V) : PMF V :=
  PMF.ofFinset (fun w => ENNReal.ofReal (Γ.ν v w)) (Γ.neighborFinset v)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => Γ.ν_nonneg v w), Γ.ν_sum_one_finset v,
        ENNReal.ofReal_one])
    (fun w hw => by
      have hnadj : ¬ Γ.Adj v w := fun h => hw ((Γ.mem_neighborFinset v w).mpr h)
      rw [Γ.ν_eq_zero_of_not_adj hnadj]
      simp)

/-- The `n`-step marginal law `μ_n^v` of the random walk started at `v`. -/
noncomputable def walkPMF (Γ : Vtlean.VTGraph V) : ℕ → V → PMF V
  | 0, v => PMF.pure v
  | (n + 1), v => (Γ.walkPMF n v).bind Γ.stepPMF

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- `stepPMF v` has finite support, contained in the neighbours of `v`. -/
lemma support_stepPMF_finite (v : V) : (Γ.stepPMF v).support.Finite := by
  apply (Γ.neighborFinset v).finite_toSet.subset
  show (Γ.stepPMF v).support ⊆ ↑(Γ.neighborFinset v)
  rw [stepPMF, PMF.support_ofFinset]
  exact Set.inter_subset_left

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- `walkPMF n v` has finite support, for every `n` and `v`. -/
lemma support_walkPMF_finite (Γ : Vtlean.VTGraph V) (n : ℕ) (v : V) :
    (Γ.walkPMF n v).support.Finite := by
  induction n generalizing v with
  | zero =>
      show (PMF.pure v).support.Finite
      rw [PMF.support_pure]
      exact Set.finite_singleton v
  | succ n ih =>
      show ((Γ.walkPMF n v).bind Γ.stepPMF).support.Finite
      rw [PMF.support_bind]
      exact Set.Finite.biUnion (ih v) (fun w _ => Γ.support_stepPMF_finite w)

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The one-step transition distribution is equivariant under the vertex-transitivity group
action. -/
lemma stepPMF_smul (g : Γ.Grp) (v : V) :
    Γ.stepPMF (g • v) = (Γ.stepPMF v).map (g • ·) := by
  classical
  apply PMF.ext
  intro w
  rw [PMF.map_apply]
  show ENNReal.ofReal (Γ.ν (g • v) w) = ∑' u, if w = g • u then ENNReal.ofReal (Γ.ν v u) else 0
  rw [tsum_eq_single (g⁻¹ • w) (fun u hu => by
    rw [if_neg]
    intro heq
    exact hu (by rw [heq, inv_smul_smul]))]
  rw [if_pos (by rw [smul_inv_smul])]
  congr 1
  have hw := Γ.weight_smul' g v (g⁻¹ • w)
  have hgg : g • (g⁻¹ • w) = w := smul_inv_smul g w
  rw [hgg] at hw
  exact hw

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The `n`-step marginal law is equivariant under the vertex-transitivity group action. -/
lemma walkPMF_smul (Γ : Vtlean.VTGraph V) (g : Γ.Grp) (n : ℕ) (v : V) :
    Γ.walkPMF n (g • v) = (Γ.walkPMF n v).map (g • ·) := by
  induction n generalizing v with
  | zero =>
      show PMF.pure (g • v) = (PMF.pure v).map (g • ·)
      rw [PMF.pure_map]
  | succ n ih =>
      show (Γ.walkPMF n (g • v)).bind Γ.stepPMF
          = ((Γ.walkPMF n v).bind Γ.stepPMF).map (g • ·)
      rw [ih, PMF.bind_map, PMF.map_bind]
      congr 1
      funext u
      exact Γ.stepPMF_smul g u

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The `(n+1)`-step walk decomposed by its *first* step: take one step, then continue for
`n` more steps. (`walkPMF`'s defining recursion instead decomposes by the *last* step; this
lemma records that the two decompositions agree, by associativity of `PMF.bind`.) -/
lemma walkPMF_succ' (Γ : Vtlean.VTGraph V) (v : V) (n : ℕ) :
    Γ.walkPMF (n + 1) v = (Γ.stepPMF v).bind (Γ.walkPMF n) := by
  induction n generalizing v with
  | zero =>
      show (Γ.walkPMF 0 v).bind Γ.stepPMF = (Γ.stepPMF v).bind (Γ.walkPMF 0)
      have h1 : Γ.walkPMF 0 v = PMF.pure v := rfl
      rw [h1, PMF.pure_bind]
      show Γ.stepPMF v = (Γ.stepPMF v).bind PMF.pure
      exact (PMF.bind_pure _).symm
  | succ n ih =>
      show (Γ.walkPMF (n + 1) v).bind Γ.stepPMF = (Γ.stepPMF v).bind (Γ.walkPMF (n + 1))
      rw [ih v, PMF.bind_bind]
      rfl

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The `1`-step walk is exactly the one-step transition distribution. -/
lemma walkPMF_one (Γ : Vtlean.VTGraph V) (v : V) : Γ.walkPMF 1 v = Γ.stepPMF v := by
  show (Γ.walkPMF 0 v).bind Γ.stepPMF = Γ.stepPMF v
  show (PMF.pure v).bind Γ.stepPMF = Γ.stepPMF v
  rw [PMF.pure_bind]

/-- The joint law of `(X_1^v, X_{n+1}^v)`: take one step, then `n` more. -/
noncomputable def jointPMF (Γ : Vtlean.VTGraph V) (n : ℕ) (v : V) : PMF (V × V) :=
  (Γ.stepPMF v).bind (fun w => (Γ.walkPMF n w).map (fun u => (w, u)))

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- `jointPMF n v` has finite support. -/
lemma support_jointPMF_finite (Γ : Vtlean.VTGraph V) (n : ℕ) (v : V) :
    (Γ.jointPMF n v).support.Finite := by
  show ((Γ.stepPMF v).bind (fun w => (Γ.walkPMF n w).map (fun u => (w, u)))).support.Finite
  rw [PMF.support_bind]
  refine Set.Finite.biUnion (Γ.support_stepPMF_finite v) (fun w _ => ?_)
  rw [PMF.support_map]
  exact (Γ.support_walkPMF_finite n w).image _

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The first marginal of `jointPMF n v` is the law of `X_1^v`. -/
lemma jointPMF_map_fst (Γ : Vtlean.VTGraph V) (n : ℕ) (v : V) :
    (Γ.jointPMF n v).map Prod.fst = Γ.stepPMF v := by
  unfold jointPMF
  rw [PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (Γ.stepPMF v)]
  congr 1
  funext w
  rw [PMF.map_comp]
  show (Γ.walkPMF n w).map (Prod.fst ∘ fun u => (w, u)) = PMF.pure w
  have heq : (Prod.fst ∘ fun u : V => (w, u)) = Function.const V w := rfl
  rw [heq]
  exact PMF.map_const _ _

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The second marginal of `jointPMF n v` is the law of `X_{n+1}^v`. -/
lemma jointPMF_map_snd (Γ : Vtlean.VTGraph V) (n : ℕ) (v : V) :
    (Γ.jointPMF n v).map Prod.snd = Γ.walkPMF (n + 1) v := by
  unfold jointPMF
  rw [PMF.map_bind, Γ.walkPMF_succ']
  congr 1
  funext w
  rw [PMF.map_comp]
  show (Γ.walkPMF n w).map (Prod.snd ∘ fun u => (w, u)) = Γ.walkPMF n w
  have heq : (Prod.snd ∘ fun u : V => (w, u)) = id := rfl
  rw [heq]
  exact PMF.map_id _

/-- The joint law of `(X_k^v, X_{k+1}^v)`: `k` steps, then one more. -/
noncomputable def shiftedPairPMF (Γ : Vtlean.VTGraph V) (k : ℕ) (v : V) : PMF (V × V) :=
  (Γ.walkPMF k v).bind (fun w => (Γ.stepPMF w).map (fun u => (w, u)))

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- `shiftedPairPMF k v` has finite support. -/
lemma support_shiftedPairPMF_finite (Γ : Vtlean.VTGraph V) (k : ℕ) (v : V) :
    (Γ.shiftedPairPMF k v).support.Finite := by
  show ((Γ.walkPMF k v).bind (fun w => (Γ.stepPMF w).map (fun u => (w, u)))).support.Finite
  rw [PMF.support_bind]
  refine Set.Finite.biUnion (Γ.support_walkPMF_finite k v) (fun w _ => ?_)
  rw [PMF.support_map]
  exact (Γ.support_stepPMF_finite w).image _

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The second marginal of `shiftedPairPMF k v` is the law of `X_{k+1}^v`. -/
lemma shiftedPairPMF_map_snd (Γ : Vtlean.VTGraph V) (k : ℕ) (v : V) :
    (Γ.shiftedPairPMF k v).map Prod.snd = Γ.walkPMF (k + 1) v := by
  unfold shiftedPairPMF
  rw [PMF.map_bind]
  have heq : ∀ w, ((Γ.stepPMF w).map (fun u => (w, u))).map Prod.snd = Γ.stepPMF w := by
    intro w
    rw [PMF.map_comp]
    show (Γ.stepPMF w).map (Prod.snd ∘ fun u => (w, u)) = Γ.stepPMF w
    have heq2 : (Prod.snd ∘ fun u : V => (w, u)) = id := rfl
    rw [heq2, PMF.map_id]
  simp_rw [heq]
  rfl

/-- The joint law of `(X_1^v, X_{n-1}^v, X_n^v)`: one step, then `(n-2)` more, then one final
step. Meaningful for `n ≥ 2`. -/
noncomputable def tripleJointPMF (Γ : Vtlean.VTGraph V) (n : ℕ) (v : V) : PMF (V × V × V) :=
  (Γ.stepPMF v).bind (fun w1 => (Γ.shiftedPairPMF (n - 2) w1).map (fun p => (w1, p)))

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- `tripleJointPMF n v` has finite support. -/
lemma support_tripleJointPMF_finite (Γ : Vtlean.VTGraph V) (n : ℕ) (v : V) :
    (Γ.tripleJointPMF n v).support.Finite := by
  show ((Γ.stepPMF v).bind
    (fun w1 => (Γ.shiftedPairPMF (n - 2) w1).map (fun p => (w1, p)))).support.Finite
  rw [PMF.support_bind]
  refine Set.Finite.biUnion (Γ.support_stepPMF_finite v) (fun w1 _ => ?_)
  rw [PMF.support_map]
  exact (Γ.support_shiftedPairPMF_finite (n - 2) w1).image _

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The `(X_1^v, X_n^v)` marginal of `tripleJointPMF n v` (dropping the middle coordinate)
is the law given by `jointPMF (n-1) v`. -/
lemma tripleJointPMF_map_fst_thd (Γ : Vtlean.VTGraph V) (n : ℕ) (hn : 2 ≤ n) (v : V) :
    (Γ.tripleJointPMF n v).map (fun p => (p.1, p.2.2)) = Γ.jointPMF (n - 1) v := by
  unfold tripleJointPMF jointPMF
  rw [PMF.map_bind]
  congr 1
  funext w1
  rw [PMF.map_comp]
  show (Γ.shiftedPairPMF (n - 2) w1).map (fun p => (w1, p.2)) = _
  have heq : (fun p : V × V => (w1, p.2)) = (fun u => (w1, u)) ∘ Prod.snd := rfl
  have hcast : n - 2 + 1 = n - 1 := by omega
  rw [heq, ← PMF.map_comp, Γ.shiftedPairPMF_map_snd, hcast]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The `(X_{n-1}^v, X_n^v)` marginal of `tripleJointPMF n v` (dropping the first coordinate)
is the law given by `shiftedPairPMF (n-1) v`. -/
lemma tripleJointPMF_map_snd_thd (Γ : Vtlean.VTGraph V) (n : ℕ) (hn : 2 ≤ n) (v : V) :
    (Γ.tripleJointPMF n v).map (fun p => (p.2.1, p.2.2)) = Γ.shiftedPairPMF (n - 1) v := by
  unfold tripleJointPMF
  rw [PMF.map_bind]
  have heq1 : (fun w1 : V => ((Γ.shiftedPairPMF (n - 2) w1).map (fun p => (w1, p))).map
      (fun q : V × (V × V) => (q.2.1, q.2.2))) = Γ.shiftedPairPMF (n - 2) := by
    funext w1
    rw [PMF.map_comp]
    show (Γ.shiftedPairPMF (n - 2) w1).map (fun p : V × V => p) = _
    exact PMF.map_id _
  rw [heq1]
  show (Γ.stepPMF v).bind (Γ.shiftedPairPMF (n - 2)) = Γ.shiftedPairPMF (n - 1) v
  unfold shiftedPairPMF
  have hbind : (Γ.stepPMF v).bind (fun w1 => (Γ.walkPMF (n - 2) w1).bind
      (fun w2 => (Γ.stepPMF w2).map (fun w3 => (w2, w3))))
      = ((Γ.stepPMF v).bind (Γ.walkPMF (n - 2))).bind
        (fun w2 => (Γ.stepPMF w2).map (fun w3 => (w2, w3))) :=
    (PMF.bind_bind _ _ _).symm
  rw [hbind]
  have hcast : (Γ.stepPMF v).bind (Γ.walkPMF (n - 2)) = Γ.walkPMF (n - 1) v := by
    rw [← Γ.walkPMF_succ' v (n - 2), show n - 2 + 1 = n - 1 from by omega]
  rw [hcast]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] in
/-- The `X_n^v` marginal of `tripleJointPMF n v` (dropping the first two coordinates)
is the law given by `walkPMF n v`. -/
lemma tripleJointPMF_map_thd (Γ : Vtlean.VTGraph V) (n : ℕ) (hn : 2 ≤ n) (v : V) :
    (Γ.tripleJointPMF n v).map (fun p => p.2.2) = Γ.walkPMF n v := by
  unfold tripleJointPMF
  rw [PMF.map_bind]
  have heq : ∀ w1, ((Γ.shiftedPairPMF (n - 2) w1).map (fun p => (w1, p))).map
      (fun q : V × (V × V) => q.2.2) = Γ.walkPMF (n - 1) w1 := by
    intro w1
    rw [PMF.map_comp]
    show (Γ.shiftedPairPMF (n - 2) w1).map Prod.snd = _
    have hcast : n - 2 + 1 = n - 1 := by omega
    rw [Γ.shiftedPairPMF_map_snd, hcast]
  simp_rw [heq]
  show (Γ.stepPMF v).bind (Γ.walkPMF (n - 1)) = Γ.walkPMF n v
  have hcast : n - 1 + 1 = n := by omega
  rw [← Γ.walkPMF_succ' v (n - 1), hcast]

/-- The entropy `H_n = H(μ_n^v)` of the `n`-step law of the random walk on `Γ` started at `v`. -/
noncomputable def entropyAt (n : ℕ) (v : V) : ℝ :=
  ProbabilityTheory.measureEntropy (Γ.walkPMF n v).toMeasure

set_option maxHeartbeats 1000000 in
/-- By vertex-transitivity, the entropy `H_n` does not depend on the basepoint `v`. -/
lemma entropyAt_indep_of_basepoint (n : ℕ) (v w : V) :
    Γ.entropyAt n v = Γ.entropyAt n w := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ.Grp v w
  have hmeas : Measurable (fun x : V => g • x) := Measurable.of_discrete
  have hinj : Function.Injective (fun x : V => g • x) := MulAction.injective g
  have hkey : (Γ.walkPMF n v).toMeasure.map (fun x : V => g • x)
      = ((Γ.walkPMF n v).map (fun x : V => g • x)).toMeasure :=
    PMF.toMeasure_map (fun x : V => g • x) (Γ.walkPMF n v) hmeas
  show ProbabilityTheory.measureEntropy (Γ.walkPMF n v).toMeasure
      = ProbabilityTheory.measureEntropy (Γ.walkPMF n w).toMeasure
  rw [← hg, Γ.walkPMF_smul g n v, ← hkey]
  exact (ProbabilityTheory.measureEntropy_map_of_injective _ _ hmeas hinj).symm

/-- The incremental entropy `h(n) = H_n - H_{n-1}` of the random walk, computed at an
arbitrary basepoint `v` (well-defined by `entropyAt_indep_of_basepoint`). -/
noncomputable def incrementalEntropy (n : ℕ) (v : V) : ℝ :=
  Γ.entropyAt (n + 1) v - Γ.entropyAt n v

/-- By vertex-transitivity, the incremental entropy `h(n)` does not depend on the basepoint
`v` (immediate from `entropyAt_indep_of_basepoint`). -/
lemma incrementalEntropy_indep_of_basepoint (n : ℕ) (v w : V) :
    Γ.incrementalEntropy n v = Γ.incrementalEntropy n w := by
  unfold incrementalEntropy
  rw [Γ.entropyAt_indep_of_basepoint (n + 1) v w, Γ.entropyAt_indep_of_basepoint n v w]

end Vtlean.VTGraph
