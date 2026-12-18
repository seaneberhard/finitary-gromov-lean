/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MomentSeries

/-! Only test the error for prefixes already controlled by induction. The first two entries are always tested. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε δ : ℝ}

def TightRows (A B : MomentGrid) (m k : ℕ) : Prop :=
  sizeTail A 0 k ≤ 1 ∧ sizeTail B 1 k ≤ 2 ∧
  sizeTail A m k ≤ 2^m ∧ sizeTail A (m+1) k ≤ 2^(m+1)

def StepMeets (L : ℕ) (ε : ℝ) (A B : MomentGrid) : Prop :=
  ∀ m ≤ L, ∀ k < L, k ≤ 1 ∨ TightRows A B m k →
    ∑ j ∈ range (k+1), ‖loopDefect A B m j‖ ≤ ε*2^m

theorem StepMeets.early (p : StepMeets L ε A B) (hi : 2 ≤ L) :
    Meets 2 ε A B := fun m h => p m (by omega) 1 hi (Or.inl le_rfl)

theorem StepMeets.triangular (p : StepMeets L ε A B) (a : A 0 0 = 1) (i : m ≤ L)
    (r : k+1 ≤ L) (t : TightRows A B m k) :
    sizeTail A m (k+1) ≤ ε*2^m + (‖B 1 0‖ + sizeTail B 1 k) *
      (‖A (m+1) 0‖ + sizeTail A (m+1) k) + sizeTail A 0 k * sizeTail A m k := by
  have e := p m i k r (Or.inr t)
  have h n : ‖A m (n+1)‖ ≤ ‖loopDefect A B m n‖ + ‖firstSum A B m n‖ + ‖tailSum A m n‖ := by
    rw [recursion_eq a B]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (sum_le_sum fun n _ => h n).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add e (first_sum_bound _ _ _ _)) (tail_sum_bound _ _ _)

end Sketch
end BGT.Gap.Power.Rotations
