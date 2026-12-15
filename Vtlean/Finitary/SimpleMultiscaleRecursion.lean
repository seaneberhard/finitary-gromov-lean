import Vtlean.Finitary.MultiscaleRecursionState
import Vtlean.Finitary.MultiscaleRunningStep

/-! # Actual finite-simple multiscale recursion and degree-scale contradiction -/

namespace Vtlean.Finitary

open scoped BigOperators Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

/-- An actual running generating set and its cumulative resources, all in the
fixed original group and word metric. -/
structure SimpleMultiscaleState (S : Finset G) (R d θ K B : ℝ) (n t : ℕ) where
  data : MultiscaleRecursionState n θ K B t
  generators : Finset G
  symmetric : ∀ s ∈ generators, s⁻¹ ∈ generators
  generates : Subgroup.closure (generators : Set G) = ⊤
  growth : MultiscaleGrowthBounds generators (R ^ data.u) (d / data.u) data.degrees n
  locality : generators ⊆ wordBall S ⌊R ^ data.budget⌋₊

noncomputable def SimpleMultiscaleState.initial (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R) (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (θ K : ℝ) (n : ℕ) :
    SimpleMultiscaleState S R d θ K (multiscaleInitialPotentialFactor n * d) n 0 where
  data := MultiscaleRecursionState.initial d θ K n
  generators := S
  symmetric := hsym
  generates := hgen
  growth := by
    simpa only [MultiscaleRecursionState.initial, Real.rpow_one, div_one] using
      multiscale_initial_growth_bounds S hR hvol n
  locality := by
    simp only [MultiscaleRecursionState.initial, Real.rpow_zero, Nat.floor_one]
    intro s hs
    simpa only [wordBall, pow_one] using (Finset.mem_insert_of_mem hs : s ∈ insert (1 : G) S)

/-- Actual ball cardinalities supply terminal nonnegativity and close the
cumulative resource bounds at every constructed state. -/
theorem SimpleMultiscaleState.control {S : Finset G} {R d θ K B : ℝ} {n t : ℕ}
    (x : SimpleMultiscaleState S R d θ K B n t) (hR : 1 < R)
    (hK : 0 < K) (hB : 0 < B) (hθ : 0 ≤ θ) (hθmax : θ ≤ 0.00000001) :
    x.data.budget ≤ 0.01 ∧ 0.99 ≤ x.data.u ∧ (t : ℝ) ≤ 4864 * K * B := by
  have hnonneg := (multiscale_growth_degrees_nonneg x.generators
    (Real.one_lt_rpow hR x.data.u_pos) x.growth).2
  have hP : 0 ≤ ∑ j : Fin n, x.data.degrees j :=
    Finset.sum_nonneg fun j _ => hnonneg j j.isLt
  have h := x.data.control hK hB hθ hθmax hP
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A genuine same-group reduction constructs the next state. The radius,
outer degree and cumulative original word metric all update exactly. -/
noncomputable def SimpleMultiscaleState.advance {S : Finset G} {R d θ K B : ℝ}
    {n t : ℕ} (x : SimpleMultiscaleState S R d θ K B n t) (i : Fin n) (D : ℝ)
    (hR : 1 < R) (hK : 0 < K) (hB : 0 < B) (hθ : 0 ≤ θ)
    (hθmax : θ ≤ 0.00000001) (hD : 1 ≤ D)
    (hκ : 0 ≤ multiscaleBudget θ K B D) (hκmax : multiscaleBudget θ K B D < 1)
    (T : Finset G) (hsym : ∀ s ∈ T, s⁻¹ ∈ T)
    (hgen : Subgroup.closure (T : Set G) = ⊤)
    (hshort : T ⊆ wordBall x.generators ⌊(R ^ x.data.u) ^ multiscaleBudget θ K B D⌋₊)
    (hnew : MultiscaleGrowthBounds T
      ((R ^ x.data.u) ^ (1 - multiscaleBudget θ K B D))
      ((d / x.data.u) / (1 - multiscaleBudget θ K B D))
      (multiscaleUpdatedDegree x.data.degrees i (D / (2432 * K))
        (multiscaleBudget θ K B D)) n) : SimpleMultiscaleState S R d θ K B n (t + 1) where
  data := x.data.advance i D hK hB hθ hθmax hD hκ hκmax
  generators := T
  symmetric := hsym
  generates := hgen
  growth := by
    simpa only [MultiscaleRecursionState.advance, ← Real.rpow_mul (by linarith : 0 ≤ R),
      div_div] using hnew
  locality := by
    exact multiscale_generator_locality_step hR.le x.data.u_max hκ x.locality hshort

/-- The finite-simple half of the manuscript's degree-induction lemma, with
the scale constant chosen before the group. Actual recursive states are
constructed at every finite length and contradict their derived stage bound. -/
theorem exists_uniform_finite_simple_multiscale_degree_bound {α b : ℝ}
    (hα : 1 ≤ α) (hαmax : α < 2) (hb : 0 < b) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 200000 ≤ C ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] [Finite G] [IsSimpleGroup G],
      ∀ (S : Finset G) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
        (hgen : Subgroup.closure (S : Set G) = ⊤) (R d : ℝ),
      (¬ ∀ x y : G, x * y = y * x) → 1 ≤ d → 1 < R →
      R ≤ wordDiameter S hsym hgen → ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d →
      (∀ (U : Finset G) (hsymU : ∀ s ∈ U, s⁻¹ ∈ U)
        (hgenU : Subgroup.closure (U : Set G) = ⊤), ∀ r : ℝ, 1 < r →
          r ≤ wordDiameter U hsymU hgenU →
          b * (Real.log r) ^ α ≤ Real.log ((wordBall U ⌊r⌋₊).card : ℝ)) →
      Real.log R < C * d ^ (2 / α + 1 / (n : ℝ)) := by
  let A := multiscaleInitialPotentialFactor n
  let θ : ℝ := 0.00000001
  have hA : 1 ≤ A := multiscaleInitialPotentialFactor_ge_one hn
  obtain ⟨C, hC, hstep⟩ := exists_uniform_simple_multiscale_step (θ := θ) hα hαmax hA
    (by norm_num [θ]) (by norm_num [θ]) hb n hn
  refine ⟨C, hC, ?_⟩
  intro G _ _ _ _ S hsym hgen R d hnonab hd hR hdiam hvol hgrowth
  let : MeasurableSpace G := ⊤
  let K := (20480 * d) ^ (1 / (n : ℝ))
  let B := A * d
  have hK : 0 < K := by dsimp only [K]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  by_contra hfalse
  have hscale : C * d ^ (2 / α + 1 / (n : ℝ)) ≤ Real.log R := le_of_not_gt hfalse
  have hnext : ∀ t : ℕ, ∀ x : SimpleMultiscaleState S R d θ K B n t,
      Nonempty (SimpleMultiscaleState S R d θ K B n (t + 1)) := by
    intro t x
    obtain ⟨hbudget, hu, _⟩ := x.control hR hK hB (by norm_num [θ]) (by norm_num [θ])
    have houter := multiscale_outer_degree_stability (by linarith : 0 ≤ d) hu x.data.u_max
    have hlogs := multiscale_log_radius_stability hR.le hu x.data.u_max
    have hrunning : 1 < R ^ x.data.u := Real.one_lt_rpow hR x.data.u_pos
    have hproper := multiscale_nonexhaustion_of_original_diameter S x.generators hsym hgen
      hR hdiam x.data.u_max hbudget x.locality
    obtain ⟨i, hi, D, hD, _, hκ, hκmax, T, hsymT, hgenT, hshortT, hnew⟩ :=
      hstep x.generators d (Real.log R) (R ^ x.data.u) (d / x.data.u) x.data.degrees
        hnonab x.symmetric x.generates hd hscale hrunning.le (hd.trans houter.1)
        (by nlinarith [houter.2]) hlogs.1 hlogs.2 x.growth hproper hgrowth
    have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
    exact ⟨x.advance ⟨i, hi⟩ D hR hK hB (by norm_num [θ]) (by norm_num [θ])
      hDreal hκ.le (hκmax.trans_lt (by norm_num : (0.001 : ℝ) < 1))
      T hsymT hgenT hshortT hnew⟩
  have hstates : ∀ t : ℕ, Nonempty (SimpleMultiscaleState S R d θ K B n t) := by
    intro t
    induction t with
    | zero => exact ⟨SimpleMultiscaleState.initial S hsym hgen hR.le hvol θ K n⟩
    | succ t ih =>
      obtain ⟨x⟩ := ih
      exact hnext t x
  obtain ⟨t, ht⟩ := exists_nat_gt (4864 * K * B)
  obtain ⟨x⟩ := hstates t
  have hbound := (x.control hR hK hB (by norm_num [θ]) (by norm_num [θ])).2.2
  exact (not_lt_of_ge hbound) ht

end Vtlean.Finitary
