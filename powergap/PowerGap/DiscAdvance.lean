/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscRows

/-! On the boundary of the bootstrap bounds the moment equation gives a strict improvement. -/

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

def residual (N : ℕ) (A B : MomentGrid) (m : ℕ) (z : ℂ) :=
  poly N (A 0) z * rowNext N A m z - poly N (B 1) z * (z * poly N (A (m+1)) z)

theorem Round.head (r : Round N A b z) (a : MixedStart A b) (u : m+1 ≤ N) :
    ‖poly N (A (m+1)) z‖ ≤ mixedHead b m + mixedTail b (m+1) :=
  (norm_le_norm_sub_add _ (A (m+1) 0)).trans
    ((add_le_add (r _ u) (a.2 m)).trans_eq (add_comm _ _))

theorem advance_eq (a : A 0 0 = 1) (N m : ℕ) (B : MomentGrid) (z : ℂ) :
    row N A m z =
      (residual N A B m z - poly N (A 0) z*(A m N*z^N)) +
      poly N (B 1) z * (z*poly N (A (m+1)) z) - row N A 0 z * row N A m z := by
  rw [residual,endpoint,row,row,a]
  ring

theorem Round.advance (p : Round N A b z) (q : Round N B (!b) z)
    (a : MixedStart A b) (d : MixedStart B (!b)) (u : m < N) (f : Bounded A)
    (v : ‖z‖ ≤ 1) (ep : ‖z‖^N ≤ tol) (r : ‖residual N A B m z‖ ≤ 1/10000*2^m) :
    ‖row N A m z‖ < mixedTail b m := by
  have g : ‖poly N (A 0) z‖ ≤ 2 := by simpa using p.full f (Nat.zero_le N)
  have e : ‖poly N (A 0) z * (A m N*z^N)‖ ≤ 2 * tol := by
    rw [norm_mul,norm_mul,norm_pow]
    exact mul_le_mul g ((mul_le_of_le_one_left (by positivity) (f _ _)).trans ep)
      (by positivity) (by norm_num)
  have r' : ‖residual N A B m z - poly N (A 0) z * (A m N*z^N)‖ < 1/1000 * 2^m := by
    refine (norm_sub_le _ _).trans_lt ((add_le_add r e).trans_lt ?_)
    unfold tol
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]
  rw [advance_eq a.1 N m B z]
  refine (norm_sub_le _ _).trans_lt ((add_le_add_left (norm_add_le _ _) _).trans_lt ?_)
  rw [norm_mul,norm_mul,norm_mul]
  have y := q.head d (by omega : 0+1 ≤ N)
  have t := (mul_le_of_le_one_left (norm_nonneg (poly N (A (m+1)) z)) v).trans
    (p.head a u)
  exact lt_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le r'
    (mul_le_mul y t (by positivity) ((norm_nonneg _).trans y)))
      (mul_le_mul (p 0 (by omega)) (p m u.le) (norm_nonneg _) (mixedTail_nonneg _ _)))
    (mixed_advance b m)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
