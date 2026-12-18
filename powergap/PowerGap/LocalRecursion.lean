/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.RowRoom
public import PowerGap.AsymmetricMoment

/-! An induction on controlled prefixes closes the two recurrences together. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε δ : ℝ}

variable {b : Bool}

theorem mixed_tail_power (b : Bool) (m : ℕ) : mixedTail b m ≤ 2^m := by
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedTail]
  | k+2 =>
    rw [mixedTail,pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

theorem tight_step (x : MixedWithin A b L k) (y : MixedWithin B (!b) L k)
    (u : m+(k+1) ≤ L+1) : TightRows A B m k := by
  have f (i : ℕ) (h : i+k ≤ L+1) := (x i h).trans (mixed_tail_power _ _)
  refine ⟨by simpa using f 0 (by omega),?_,f _ (by omega),f _ (by omega)⟩
  simpa using (y 1 (by omega)).trans (mixed_tail_power _ _)

theorem MixedWithin.step_local (p : StepMeets L ε A B) (q : ε ≤ 1/1000)
    (a : MixedStart A b) (d : MixedStart B (!b))
    (x : MixedWithin A b L k) (y : MixedWithin B (!b) L k) (r : k+1 ≤ L) :
    MixedWithin A b L (k+1) := by
  intro m u
  refine (p.triangular a.1 (by omega : m ≤ L) r (tight_step x y u)).trans (le_trans ?_ (mixed_advance b m))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right q (by positivity)) (mul_le_mul (add_le_add (d.2 0) (y 1 (by omega)))
    (add_le_add (a.2 m) (x (m+1) (by omega))) (add_nonneg (norm_nonneg _) (tail_nonneg _ _ _))
      (add_nonneg (by norm_num [mixedHead]) (mixedTail_nonneg _ _)))) ?_
  exact mul_le_mul (x 0 (by omega)) (x m (by omega)) (tail_nonneg _ _ _) (mixedTail_nonneg _ _)

theorem local_recursion (p : StepMeets L ε A B) (r : StepMeets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) (l : k ≤ L) :
    MixedWithin A true L k ∧ MixedWithin B false L k := by
  induction k with
  | zero => exact ⟨mixed_zero _ _ _,mixed_zero _ _ _⟩
  | succ k ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    exact ⟨MixedWithin.step_local p q a d x y l,MixedWithin.step_local r q d a y x l⟩

theorem local_summable (p : StepMeets L ε A B) (r : StepMeets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) :
    ∑ k ∈ range L, ‖A 0 (k+1)‖ ≤ 1/100 :=
  (local_recursion p r q a d le_rfl).1 0 (by omega)

end Sketch
end BGT.Gap.Power.Rotations
