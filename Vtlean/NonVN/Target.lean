import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Nilpotent

/-!
# Type contract for Eberhard–Manners, December 9 revision

This file specifies the goal. No proof of the goal is assumed or declared.
The presentation is meaningful on all groups, without a word-problem oracle.
We only use nonnegative radii. For negative inputs the natural floor clips at zero.
-/

noncomputable section
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u
variable {G : Type u} [Group G]

/-- The symmetric alphabet, including identity as padding. -/
def alphabet (S : Finset G) : Finset G := by
  classical
  exact insert 1 (S ∪ S⁻¹)

/-- The finite ball formed from words of length at most a real radius. -/
def ball (S : Finset G) (R : ℝ) : Finset G := by
  classical
  exact (alphabet S) ^ ⌊R⌋₊

/-- The exact right side in Corollary non-vn (lines 161–168). -/
def growthTerm (b R : ℝ) : ℝ :=
  b * (log R) ^ 2 / (log (exp 1 + log R)) ^ 4

/-- The target at one universe level. The constant precedes all group data. -/
def Target : Prop :=
  ∃ b : ℝ, 0 < b ∧
    ∀ {G : Type u} [Group G] (S : Finset G),
      Subgroup.closure (S : Set G) = ⊤ →
      ¬ Group.IsVirtuallyNilpotent G →
      ∀ R : ℝ, 1 ≤ R →
        growthTerm b R ≤ log ((ball S R).card : ℝ)

/-- Unfolding test using definitions independent of the names above. -/
theorem target_literal : Target.{u} ↔
    (∃ b : ℝ, 0 < b ∧
      ∀ {G : Type u} [Group G] (S : Finset G),
        Subgroup.closure (S : Set G) = ⊤ →
        ¬ (∃ H : Subgroup G, Group.IsNilpotent H ∧ H.FiniteIndex) →
        ∀ R : ℝ, 1 ≤ R →
          b * (Real.log R) ^ 2 / (Real.log (Real.exp 1 + Real.log R)) ^ 4 ≤
            Real.log ((@Finset.card G (by
              classical
              exact (insert 1 (S ∪ S⁻¹) : Finset G) ^ (Nat.floor R))) : ℝ)) := by
  rfl

end Vtlean.NonVN
