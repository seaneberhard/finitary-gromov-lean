import Vtlean.GrowthEntropy

/-!
# Foundations for the Carne--Varopoulos estimate

The sharp growth half of the argument needs the off-diagonal estimate

`mu_n^v(w) <= 2 * exp (-dist(v,w)^2 / (2n))`.

Mathlib currently has no packaged Carne--Varopoulos theorem.  This file records the first
structural ingredient of the custom proof: the transition operator is symmetric not just in one
step but at every time.  It also names the exact pointwise property consumed by the localization
layer.  `CarneVaropoulosProof.lean` proves that every `VTGraph` has this property; no unproved
trusted declaration or structure field is introduced here.
-/

open scoped ENNReal ProbabilityTheory

namespace Vtlean.VTGraph

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (Γ : Vtlean.VTGraph V)

/-- Symmetry of the one-step transition mass. -/
lemma stepPMF_apply_symm (v w : V) : Γ.stepPMF v w = Γ.stepPMF w v := by
  change ENNReal.ofReal (Γ.ν v w) = ENNReal.ofReal (Γ.ν w v)
  rw [Γ.ν_symm]

/-- Symmetry (reversibility for counting measure) of every `n`-step transition mass. -/
theorem walkPMF_apply_symm (n : ℕ) (v w : V) :
    Γ.walkPMF n v w = Γ.walkPMF n w v := by
  induction n generalizing v w with
  | zero =>
      show PMF.pure v w = PMF.pure w v
      by_cases h : v = w
      · subst w
        rfl
      · simp [h, Ne.symm h]
  | succ n ih =>
      change ((Γ.walkPMF n v).bind Γ.stepPMF) w = Γ.walkPMF (n + 1) w v
      rw [Γ.walkPMF_succ' w n, PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr (fun u => ?_)
      rw [ih v u, Γ.stepPMF_apply_symm u w]
      exact mul_comm _ _

/-- The precise Carne--Varopoulos pointwise estimate required by the manuscript's sharp
entropy localization argument.  This predicate is the interface between the generic estimate
and its consumers; `hasCarneVaropoulosBound` proves it for every `VTGraph`. -/
def HasCarneVaropoulosBound : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ v w : V,
    (Γ.walkPMF n v w).toReal ≤
      2 * Real.exp
        (-((Γ.toSimpleGraph.dist v w : ℝ) ^ 2) / (2 * (n : ℝ)))

end Vtlean.VTGraph
