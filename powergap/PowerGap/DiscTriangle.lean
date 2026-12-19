/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscRows

/-! Triangular truncation of a square sum isolates those coefficients tested by a finite design. -/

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

theorem diagonal (f : ℕ → ℕ → ℂ) (p : n < N) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if i+j=n then f i j else 0) =
      ∑ i ∈ range (n+1), f i (n-i) := by
  rw [← sum_subset (range_mono p : range (n+1) ⊆ range N) (f := fun i =>
    ∑ j ∈ range N, if i+j=n then f i j else 0) ?_]
  · refine sum_congr rfl fun i hi => ?_
    have a := mem_range.mp hi
    rw [sum_eq_single_of_mem (n-i) (mem_range.mpr (by omega : n-i < N))]
    · exact ite_eq_left (by omega)
    intro j _ w
    exact ite_eq_right (by omega)
  intro i _ a
  rw [mem_range] at a
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem triangle (f : ℕ → ℕ → ℂ) (p : n ≤ N) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if i+j<n then f i j else 0) =
      ∑ k ∈ range n, ∑ i ∈ range (k+1), f i (k-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h (i j : ℕ) : (if i+j<n+1 then f i j else 0) =
        (if i+j<n then f i j else 0) + (if i+j=n then f i j else 0) := by
      split_ifs <;> first | omega | simp
    simp_rw [h,sum_add_distrib]
    rw [sum_range_succ _ n,diagonal f p,ih (by omega)]

def grid (N : ℕ) (f : ℕ → ℕ → ℂ) (z : ℂ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, f i j * z^(i+j+1)

theorem grid_low (f : ℕ → ℕ → ℂ) (N : ℕ) (z : ℂ) :
    (∑ i ∈ range N, ∑ j ∈ range N, if i+j<N then f i j*z^(i+j+1) else 0) =
      ∑ k ∈ range N, (∑ i ∈ range (k+1), f i (k-i))*z^(k+1) := by
  rw [triangle (fun i j => f i j*z^(i+j+1)) le_rfl]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
