/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MomentSeries

/-! Simultaneous induction on the length in the two possible orders. Only the first two nonconstant moments need to start small. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε : ℝ}

def headAllowance : ℕ → ℝ
  | 0 => 2/100
  | 1 => 6/100
  | _+2 => 1

def tailAllowance : ℕ → ℝ
  | 0 => 1/100
  | 1 => 3/100
  | j+2 => 1/10 * 2^j

def SmallStart (A : MomentGrid) := A 0 0 = 1 ∧ ∀ m, ‖A (m+1) 0‖ ≤ headAllowance m

def Within (A : MomentGrid) (L k : ℕ) :=
  ∀ m, m+k ≤ L+1 → sizeTail A m k ≤ tailAllowance m

theorem tail_pos (m : ℕ) : 0 ≤ tailAllowance m := by
  match m with
  | 0 | 1 => norm_num [tailAllowance]
  | j+2 => rw [tailAllowance]; positivity

theorem advance_allowance (m : ℕ) :
    1/1000 * 2^m + (headAllowance 0 + tailAllowance 1)*(headAllowance m + tailAllowance (m+1))
      + tailAllowance 0 * tailAllowance m ≤ tailAllowance m := by
  match m with
  | 0 | 1 => norm_num [headAllowance,tailAllowance]
  | j+2 =>
    have a : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    change _ + (headAllowance 0 + tailAllowance 1)*(headAllowance (j+2) + tailAllowance (j+1+2))
      + tailAllowance 0 * tailAllowance (j+2) ≤ _
    norm_num [headAllowance,tailAllowance,pow_succ]
    linarith

theorem tail_nonneg (A : MomentGrid) (m k : ℕ) : 0 ≤ sizeTail A m k :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem Within.step (p : Meets L ε A B) (q : ε ≤ 1/1000)
    (a : SmallStart A) (b : SmallStart B)
    (x : Within A L k) (y : Within B L k) (r : k+1 ≤ L) : Within A L (k+1) := by
  intro m u
  refine (p.triangular a.1 (by omega : m ≤ L) r).trans (le_trans ?_ (advance_allowance m))
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right q (by positivity)) (mul_le_mul (add_le_add (b.2 0) (y 1 (by omega)))
    (add_le_add (a.2 m) (x (m+1) (by omega))) (add_nonneg (norm_nonneg _) (tail_nonneg _ _ _))
      (by norm_num [headAllowance,tailAllowance]))) ?_
  exact mul_le_mul (x 0 (by omega)) (x m (by omega)) (tail_nonneg _ _ _) (tail_pos _)

theorem within_zero (A : MomentGrid) (L : ℕ) : Within A L 0 := by
  intro m _
  simpa [sizeTail] using tail_pos m

theorem simultaneous_recursion (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : SmallStart A) (b : SmallStart B) (l : k ≤ L) : Within A L k ∧ Within B L k := by
  induction k with
  | zero => exact ⟨within_zero _ _,within_zero _ _⟩
  | succ k ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    exact ⟨Within.step p q a b x y l,Within.step r q b a y x l⟩

theorem moments_summable (p : Meets L ε A B) (r : Meets L ε B A) (q : ε ≤ 1/1000)
    (a : SmallStart A) (b : SmallStart B) :
    ∑ k ∈ range L, ‖A 0 (k+1)‖ ≤ 1/100 :=
  (simultaneous_recursion p r q a b le_rfl).1 0 (by omega)

end Sketch
end BGT.Gap.Power.Rotations
