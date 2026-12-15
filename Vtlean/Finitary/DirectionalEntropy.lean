import Vtlean.Finitary.RepresentationWalk
import Vtlean.GibbsVariational

/-!
# Directional entropy of the actual first-step walk laws

The divergence is the finite-support expectation of the log likelihood ratio.
Support inclusion is proved for every supported first step. Its uniform average
is exactly the already constructed Cayley entropy increment.
-/

namespace Vtlean.Finitary

open MeasureTheory
open scoped ENNReal

section FiniteDivergence
variable {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- Log-likelihood expectation. The finite-support and absolute-continuity
hypotheses on the laws below ensure this is the usual finite relative entropy. -/
noncomputable def finiteRelativeEntropy (p q : PMF Ω) : ℝ :=
  ∫ x, Real.log ((p x).toReal / (q x).toReal) ∂p.toMeasure

theorem finiteRelativeEntropy_eq_sum (p q : PMF Ω) (T : Finset Ω)
    (hp : p.support ⊆ (T : Set Ω)) :
    finiteRelativeEntropy p q =
      ∑ x ∈ T, (p x).toReal * Real.log ((p x).toReal / (q x).toReal) := by
  rw [finiteRelativeEntropy, PMF.integral_eq_sum_of_support_subset hp]
  rfl

/-- Gibbs' inequality with support inclusion, with no convention hiding singular mass. -/
theorem finiteRelativeEntropy_nonneg (p q : PMF Ω) (hq : q.support.Finite)
    (hpq : p.support ⊆ q.support) : 0 ≤ finiteRelativeEntropy p q := by
  have hp : p.support ⊆ (hq.toFinset : Set Ω) := by simpa using hpq
  have hq' : q.support ⊆ (hq.toFinset : Set Ω) := by simp
  have habs : ∀ x ∈ hq.toFinset, q x = 0 → p x = 0 := by
    intro x _ hqx
    by_contra hpx
    exact (PMF.mem_support_iff q x).mp (hpq ((PMF.mem_support_iff p x).mpr hpx)) hqx
  rw [finiteRelativeEntropy_eq_sum p q hq.toFinset hp]
  have h := PMF.gibbs_variational_le hq.toFinset p q hp hq' habs (fun _ => 0)
  simpa using h

variable {W : Type*} [MeasurableSpace W] [DiscreteMeasurableSpace W]

/-- The divergence from a finite mixture averages to its mutual information. -/
theorem integral_finiteRelativeEntropy_eq_mutualInfo (φ : PMF W) (ψ : W → PMF Ω)
    (hW : φ.support.Finite) (hU : (⋃ w ∈ φ.support, (ψ w).support).Finite) :
    (∫ w, finiteRelativeEntropy (ψ w) (φ.bind ψ) ∂φ.toMeasure) =
      ProbabilityTheory.measureMutualInfo
        (φ.bind (fun w => (ψ w).map (fun x => (w, x)))).toMeasure := by
  rw [PMF.integral_eq_sum_of_support_subset (s := hW.toFinset) (by simp),
    PMF.measureMutualInfo_bindMap_eq φ ψ hW hU]
  apply Finset.sum_congr rfl
  intro w hw
  have hp : (ψ w).support ⊆ (hU.toFinset : Set Ω) := by
    intro x hx
    apply hU.mem_toFinset.mpr
    exact Set.mem_iUnion₂.mpr ⟨w, hW.mem_toFinset.mp hw, hx⟩
  rw [finiteRelativeEntropy_eq_sum _ _ _ hp, smul_eq_mul]

end FiniteDivergence

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- A walk started at `x` is the left translate of the walk started at the identity. -/
theorem generatorWalk_eq_map_left (S : Finset G) (hS : S.Nonempty) (n : ℕ) (x : G) :
    generatorWalk S hS n x = (generatorWalk S hS n 1).map (x * ·) := by
  induction n with
  | zero => simp [generatorWalk, PMF.pure_map]
  | succ n ih =>
      rw [generatorWalk, generatorWalk, ih, PMF.bind_map, PMF.map_bind]
      apply congrArg (PMF.bind (generatorWalk S hS n 1))
      funext y
      change (PMF.uniformOfFinset S hS).map (fun s => (x * y) * s) =
        ((PMF.uniformOfFinset S hS).map (y * ·)).map (x * ·)
      rw [PMF.map_comp]
      apply congrArg (fun f : G → G => (PMF.uniformOfFinset S hS).map f)
      funext s
      exact mul_assoc x y s

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- Exact decomposition of the walk from the identity by its first generator. -/
theorem generatorWalk_succ_one (S : Finset G) (hS : S.Nonempty) (n : ℕ) :
    generatorWalk S hS (n + 1) 1 = (PMF.uniformOfFinset S hS).bind (generatorWalk S hS n) := by
  rw [generatorWalk_succ_first]
  have he : (fun x : G => 1 * x) = id := by ext x; simp
  rw [he, PMF.map_id]

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- Every supported branch law is absolutely continuous with respect to the mixture. -/
theorem generatorWalk_branch_support_subset (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) {s : G} (hs : s ∈ S) :
    (generatorWalk S hS n s).support ⊆ (generatorWalk S hS (n + 1) 1).support := by
  rw [generatorWalk_succ_one, PMF.support_bind, PMF.support_uniformOfFinset]
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩

/-- Directional divergence at terminal time `n`; the branch has `n-1` remaining steps. -/
noncomputable def generatorDirectionalEntropy (S : Finset G) (hS : S.Nonempty)
    (n : ℕ) (s : G) : ℝ :=
  finiteRelativeEntropy (generatorWalk S hS (n - 1) s) (generatorWalk S hS n 1)

theorem generatorDirectionalEntropy_nonneg (S : Finset G) (hS : S.Nonempty)
    {n : ℕ} (hn : 0 < n) {s : G} (hs : s ∈ S) :
    0 ≤ generatorDirectionalEntropy S hS n s := by
  apply finiteRelativeEntropy_nonneg _ _ (generatorWalk_support_finite S hS n 1)
  simpa only [Nat.sub_add_cancel hn] using generatorWalk_branch_support_subset S hS (n - 1) hs

section Cayley
variable [DecidableEq G]

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- The first-step/end-point joint law is the existing Cayley joint walk law. -/
theorem cayley_jointPMF_eq_generator (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    (cayleyVTGraph S hS hsym h1 hgen).jointPMF n 1 =
      (PMF.uniformOfFinset S hS).bind
        (fun s => (generatorWalk S hS n s).map (fun x => (s, x))) := by
  rw [Vtlean.VTGraph.jointPMF, cayley_stepPMF_eq_uniform]
  have he : (fun x : G => 1 * x) = id := by ext x; simp
  rw [he, PMF.map_id]
  simp only [cayley_walkPMF_eq_generatorWalk]

/-- The average directional divergence equals the actual entropy increment. -/
theorem generatorDirectionalEntropy_average (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {n : ℕ} (hn : 0 < n) :
    (S.card : ℝ)⁻¹ * ∑ s ∈ S, generatorDirectionalEntropy S hS n s =
      generatorEntropy S hS n - generatorEntropy S hS (n - 1) := by
  have hU : (⋃ s ∈ (PMF.uniformOfFinset S hS).support,
      (generatorWalk S hS (n - 1) s).support).Finite := by
    rw [PMF.support_uniformOfFinset]
    exact S.finite_toSet.biUnion (fun s _ => generatorWalk_support_finite S hS (n - 1) s)
  have hm := integral_finiteRelativeEntropy_eq_mutualInfo (PMF.uniformOfFinset S hS)
    (generatorWalk S hS (n - 1)) (by simp) hU
  rw [← generatorWalk_succ_one, Nat.sub_add_cancel hn, integral_uniform_generators,
    ← cayley_jointPMF_eq_generator S hS hsym h1 hgen,
    Vtlean.VTGraph.measureMutualInfo_jointPMF_eq, Vtlean.VTGraph.incrementalEntropy,
    Nat.sub_add_cancel hn, cayley_entropyAt_eq, cayley_entropyAt_eq] at hm
  exact hm

/-- In particular each directional divergence is at most `|S|` times the entropy increment. -/
theorem generatorDirectionalEntropy_le_card_mul_increment (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {n : ℕ} (hn : 0 < n)
    {s : G} (hs : s ∈ S) :
    generatorDirectionalEntropy S hS n s ≤
      S.card * (generatorEntropy S hS n - generatorEntropy S hS (n - 1)) := by
  have h := generatorDirectionalEntropy_average S hS hsym h1 hgen hn
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have he := congrArg ((S.card : ℝ) * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at he
  rw [← he]
  exact Finset.single_le_sum (fun t ht => generatorDirectionalEntropy_nonneg S hS hn ht) hs

end Cayley

end Vtlean.Finitary
