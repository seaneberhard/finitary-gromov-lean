/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscDebit
public import PowerGap.LocalRecursion

/-! Radial row polynomials for the two orders of the letters. The last endpoint is kept separate. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N K n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

variable {A B : MomentGrid} {b : Bool}

def row (N : ℕ) (A : MomentGrid) (m : ℕ) (z : ℂ) := poly N (A m) z - A m 0

def rowNext (N : ℕ) (A : MomentGrid) (m : ℕ) (z : ℂ) :=
  z*poly N (fun j => A m (j+1)) z

theorem endpoint (N : ℕ) (A : MomentGrid) (m : ℕ) (z : ℂ) :
    rowNext N A m z = row N A m z + A m N * z^N := by
  have d := poly_append 1 N (A m) z
  rw [add_comm 1,poly_succ,pow_one,show poly 1 (A m) z = A m 0 by simp [poly]] at d
  simp_rw [add_comm 1] at d
  unfold row rowNext
  linear_combination -d

theorem row_zero (p : 0 < N) (A : MomentGrid) (m : ℕ) : row N A m 0 = 0 := by
  rw [row,poly,sum_eq_single_of_mem 0 (mem_range.mpr p),pow_zero,mul_one,sub_self]
  intro i _ hi
  rw [zero_pow hi,mul_zero]

def Round (N : ℕ) (A : MomentGrid) (b : Bool) (z : ℂ) :=
  ∀ m ≤ N, ‖row N A m z‖ ≤ mixedTail b m

def Both (N : ℕ) (A : MomentGrid) (b : Bool) (z : ℂ) :=
  Round N A b z ∧ Round N A b (conj z)

def Bounded (A : MomentGrid) := ∀ m i, ‖A m i‖ ≤ 1

theorem Round.full (a : Round N A b z) (f : Bounded A) (d : m ≤ N) :
    ‖poly N (A m) z‖ ≤ 2*2^m := by
  have r := (norm_le_norm_sub_add (poly N (A m) z) (A m 0)).trans
    (add_le_add ((a m d).trans (mixed_tail_power _ _)) (f m 0))
  linarith only [r,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]

theorem Round.next (a : Round N A b z) (f : Bounded A) (d : m ≤ N) (u : ‖z‖ ≤ 1) :
    ‖rowNext N A m z‖ ≤ 2*2^m := by
  rw [endpoint]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow]
  have y := mul_le_of_le_one_right (norm_nonneg (A m N)) (pow_le_one₀ (norm_nonneg _) u (n := N))
  have r := add_le_add ((a m d).trans (mixed_tail_power _ _)) (y.trans (f m N))
  linarith only [r,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
