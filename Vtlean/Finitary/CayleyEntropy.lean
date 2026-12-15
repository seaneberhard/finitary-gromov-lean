import Vtlean.Finitary.CayleyGraph
import Vtlean.Finitary.GoodTime
import Mathlib.Probability.Distributions.Uniform

/-!
# The product walk and its good entropy time

The PMF recursion appends an independent uniform generator on the right. We
identify it with the weighted Cayley walk, then transfer the checked entropy
theorem using the exact equality of graph balls and word balls.
-/

namespace Vtlean.Finitary

open scoped ENNReal ProbabilityTheory

variable {G : Type*} [Group G] [DecidableEq G]

/-- The law of `x * Y₁ * ... * Yₙ`, with independent uniform generators. -/
noncomputable def generatorWalk (S : Finset G) (hS : S.Nonempty) : ℕ → G → PMF G
  | 0, x => PMF.pure x
  | n + 1, x => (generatorWalk S hS n x).bind (fun y => (PMF.uniformOfFinset S hS).map (y * ·))

theorem cayley_stepPMF_eq_uniform (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    (cayleyVTGraph S hS hsym h1 hgen).stepPMF x = (PMF.uniformOfFinset S hS).map (x * ·) := by
  apply PMF.ext
  intro y
  rw [PMF.map_apply, tsum_eq_single (x⁻¹ * y)]
  · rw [ite_eq_left (by simp)]
    change ENNReal.ofReal (cayleyWeight S x y) = PMF.uniformOfFinset S hS (x⁻¹ * y)
    have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
    by_cases h : x⁻¹ * y ∈ S
    · simp [cayleyWeight, h, ENNReal.ofReal_inv_of_pos hc]
    · simp [cayleyWeight, h]
  · intro s hs
    apply ite_eq_right
    intro heq
    apply hs
    rw [heq, inv_mul_cancel_left]

theorem cayley_walkPMF_eq_generatorWalk (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) (x : G) :
    (cayleyVTGraph S hS hsym h1 hgen).walkPMF n x = generatorWalk S hS n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Vtlean.VTGraph.walkPMF, generatorWalk, ih]
      congr 1
      funext y
      exact cayley_stepPMF_eq_uniform S hS hsym h1 hgen y

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

noncomputable def generatorEntropy (S : Finset G) (hS : S.Nonempty) (n : ℕ) : ℝ :=
  ProbabilityTheory.measureEntropy (generatorWalk S hS n 1).toMeasure

omit [DiscreteMeasurableSpace G] in
theorem cayley_entropyAt_eq (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    (cayleyVTGraph S hS hsym h1 hgen).entropyAt n 1 = generatorEntropy S hS n := by
  simp only [Vtlean.VTGraph.entropyAt, generatorEntropy, cayley_walkPMF_eq_generatorWalk]

/-- The manuscript's good-time inequality for the actual product walk.
The expression `H(n)-H(n-1)` is matched to the graph API's shifted increment. -/
theorem exists_good_generator_entropy_time (S : Finset G) (hS : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (h1 : 1 ∉ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {R d : ℝ}
    (hR : 1 ≤ R) (hlog : 40 ≤ Real.log R) (hd : 0 ≤ d)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d) :
    ∃ n : ℕ, R ^ (0.6 : ℝ) < n ∧ (n : ℝ) ≤ R ^ (0.65 : ℝ) ∧
      (n : ℝ) * (generatorEntropy S hS n - generatorEntropy S hS (n - 1)) ≤ 40 * d := by
  let Γ := cayleyVTGraph S hS hsym h1 hgen
  have hv : (Γ.b 1 ⌊R⌋₊ : ℝ) ≤ R ^ d := by rw [cayleyVTGraph_volume]; exact hvol
  obtain ⟨n, hn0, hn1, hn2⟩ := Γ.exists_good_entropy_time 1 hR hlog hd hv
  have hn : 0 < n := by
    have hpow : 0 ≤ R ^ (0.6 : ℝ) := Real.rpow_nonneg (by linarith) _
    have : (0 : ℝ) < n := hpow.trans_lt hn0
    exact_mod_cast this
  refine ⟨n, hn0, hn1, ?_⟩
  simpa only [Γ, Vtlean.VTGraph.incrementalEntropy, Nat.sub_add_cancel (by omega : 1 ≤ n),
    cayley_entropyAt_eq] using hn2

/-- Identity removal allows the entropy construction for every symmetric
generating set with a proper ball. The conclusion states the cleaned walk
explicitly; it does not identify lazy and non-lazy walk laws. -/
theorem exists_good_cleaned_generator_entropy_time (S : Finset G)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    {R d : ℝ} (hR : 1 ≤ R) (hlog : 40 ≤ Real.log R) (hd : 0 ≤ d)
    (hvol : ((wordBall S ⌊R⌋₊).card : ℝ) ≤ R ^ d)
    (hproper : ∃ g : G, g ∉ wordBall S ⌊R⌋₊) :
    ∃ hT : (S.erase 1).Nonempty, ∃ n : ℕ,
      R ^ (0.6 : ℝ) < n ∧ (n : ℝ) ≤ R ^ (0.65 : ℝ) ∧
      (n : ℝ) * (generatorEntropy (S.erase 1) hT n -
        generatorEntropy (S.erase 1) hT (n - 1)) ≤ 40 * d := by
  have hT := erase_one_nonempty_of_proper_ball S hsym hgen ⌊R⌋₊ hproper
  refine ⟨hT, ?_⟩
  exact exists_good_generator_entropy_time (S.erase 1) hT (symmetric_erase_one S hsym)
    (Finset.notMem_erase 1 S) (by rw [closure_erase_one, hgen]) hR hlog hd
    (by simpa using hvol)

end Vtlean.Finitary
