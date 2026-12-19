/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscAdvance

/-! At the last row the elementary bound by the number of summands is stronger than the bootstrap threshold. -/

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

theorem large_tail (b : Bool) (m : ℕ) (p : 12 ≤ m) : (m:ℝ)+1 < mixedTail b m := by
  induction m, p using Nat.le_induction with
  | base => norm_num [mixedTail]
  | succ m p ih =>
    have eq : mixedTail b (m+1) = 2*mixedTail b m := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
      rw [show k+2+1 = k+1+2 by omega,mixedTail,mixedTail,pow_succ]
      ring
    rw [eq,Nat.cast_succ]
    linarith

theorem last (f : Bounded A) (b : Bool) (p : 12 ≤ N) (v : ‖z‖ ≤ 1) :
    ‖row N A N z‖ < mixedTail b N := by
  have l : ‖poly N (A N) z‖ ≤ N := by
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun j _ => ?_) ?_)
    · rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) v)).trans (f _ _)
    simp
  exact (norm_sub_le _ _).trans_lt ((add_le_add l (f _ _)).trans_lt (large_tail _ _ p))

end Disc

end Sketch
end BGT.Gap.Power.Rotations
