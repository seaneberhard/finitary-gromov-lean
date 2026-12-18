/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MomentInduction

/-! The second power of the first letter may have arbitrary trace. Use distinct bounds in the two orders of the recursion. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L : ℕ} {ε : ℝ} {b : Bool}

def mixedHead (b : Bool) : ℕ → ℝ
  | 0 => 2/100
  | 1 => if b then 1 else 6/100
  | _+2 => 1

def mixedTail (b : Bool) : ℕ → ℝ
  | 0 => 1/100
  | 1 => if b then 6/100 else 2/100
  | j+2 => 12/100 * 2^j

def MixedStart (A : MomentGrid) (b : Bool) :=
  A 0 0 = 1 ∧ ∀ m, ‖A (m+1) 0‖ ≤ mixedHead b m

def MixedWithin (A : MomentGrid) (b : Bool) (L k : ℕ) :=
  ∀ m, m+k ≤ L+1 → sizeTail A m k ≤ mixedTail b m

theorem mixedTail_nonneg (b : Bool) (m : ℕ) : 0 ≤ mixedTail b m := by
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedTail]
  | j+2 => rw [mixedTail]; positivity

theorem mixed_advance (b : Bool) (m : ℕ) :
    1/1000 * 2^m + (mixedHead (!b) 0 + mixedTail (!b) 1)*(mixedHead b m + mixedTail b (m+1))
      + mixedTail b 0 * mixedTail b m ≤ mixedTail b m := by
  match m with
  | 0 | 1 => cases b <;> norm_num [mixedHead,mixedTail]
  | j+2 =>
    have a : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    change _ + (mixedHead (!b) 0 + mixedTail (!b) 1)*(mixedHead b (j+2) + mixedTail b (j+1+2))
      + mixedTail b 0 * mixedTail b (j+2) ≤ _
    cases b <;> norm_num [mixedHead,mixedTail,pow_succ] <;> linarith

theorem MixedWithin.step (p : Meets L ε A B) (q : ε ≤ 1/1000)
    (a : MixedStart A b) (d : MixedStart B (!b))
    (x : MixedWithin A b L k) (y : MixedWithin B (!b) L k) (r : k+1 ≤ L) :
    MixedWithin A b L (k+1) := by
  intro m u
  refine (p.triangular a.1 (by omega : m ≤ L) r).trans (le_trans ?_ (mixed_advance b m))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right q (by positivity)) (mul_le_mul (add_le_add (d.2 0) (y 1 (by omega)))
    (add_le_add (a.2 m) (x (m+1) (by omega))) (add_nonneg (norm_nonneg _) (tail_nonneg _ _ _))
      (add_nonneg (by norm_num [mixedHead]) (mixedTail_nonneg _ _)))) ?_
  exact mul_le_mul (x 0 (by omega)) (x m (by omega)) (tail_nonneg _ _ _) (mixedTail_nonneg _ _)

theorem mixed_zero (A : MomentGrid) (b : Bool) (L : ℕ) : MixedWithin A b L 0 := by
  intro m _
  simpa [sizeTail] using mixedTail_nonneg b m

theorem asymmetric_recursion (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) (l : k ≤ L) :
    MixedWithin A true L k ∧ MixedWithin B false L k := by
  induction k with
  | zero => exact ⟨mixed_zero _ _ _,mixed_zero _ _ _⟩
  | succ k ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    exact ⟨MixedWithin.step p q a d x y l,MixedWithin.step r q d a y x l⟩

theorem asymmetric_summable (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : MixedStart A true) (d : MixedStart B false) :
    ∑ k ∈ range L, ‖A 0 (k+1)‖ ≤ 1/100 :=
  (asymmetric_recursion p r q a d le_rfl).1 0 (by omega)

end Sketch
end BGT.Gap.Power.Rotations
