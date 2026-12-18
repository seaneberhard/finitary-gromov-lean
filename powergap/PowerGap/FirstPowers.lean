/- Lean proofs for the group growth gap, 17 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.MomentInduction

/-! The first and second equations applied before the summability induction. The rough bound on the second moment uses only the unitarity bounds on the mixed moments. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

variable {A B : MomentGrid} {m k L n : ℕ} {ε : ℝ}

theorem Meets.single (p : Meets L ε A B) (a : m ≤ L) (u : k < L) :
    ‖loopDefect A B m k‖ ≤ ε*2^m :=
  le_trans (single_le_sum (f := fun n => ‖loopDefect A B m n‖)
    (fun _ _ => norm_nonneg _) (mem_range.mpr u)) (p _ a)

theorem Meets.first (p : Meets L ε A B) (a : A 0 0 = 1) (u : 1 ≤ L) :
    ‖A 0 1 - B 1 0 * A 1 0‖ ≤ ε := by
  simpa [loopDefect,convolutionTerm,a] using p.single (Nat.zero_le _) (by omega : 0 < L)

theorem degree_two (a : A 0 0 = 1) (B : MomentGrid) :
    A 0 2 = loopDefect A B 0 1 + B 1 0 * A 1 1 + B 1 1 * A 1 0 - A 0 1 * A 0 1 := by
  simp [loopDefect,sum_range_succ,convolutionTerm,a]
  ring

theorem Meets.second (p : Meets L ε A B) (a : A 0 0 = 1) (u : 2 ≤ L)
    (e : ε ≤ 1/1000) (x : ‖A 1 0‖ ≤ 1/100) (y : ‖B 1 0‖ ≤ 1/100)
    (z : ‖A 0 1‖ ≤ 2/100) (r : ‖A 1 1‖ ≤ 1) (s : ‖B 1 1‖ ≤ 1) :
    ‖A 0 2‖ ≤ 6/100 := by
  have d := p.single (Nat.zero_le _) (by omega : 1 < L)
  rw [pow_zero,mul_one] at d
  rw [degree_two a B]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (d.trans e)
      ((norm_mul_le _ _).trans (mul_le_mul y r (norm_nonneg _) (by norm_num)))))
        ((norm_mul_le _ _).trans (mul_le_mul s x (norm_nonneg _) (by norm_num)))))
          ((norm_mul_le _ _).trans (mul_le_mul z z (norm_nonneg _) (by norm_num)))).trans ?_)
  norm_num

theorem both_start (a : A 0 0 = 1) (x : ‖A 1 0‖ ≤ 2/100) (y : ‖A 2 0‖ ≤ 6/100)
    (h : ∀ m, ‖A m 0‖ ≤ 1) : SmallStart A := by
  refine ⟨a,?_⟩
  rintro (_ | _ | m)
  · exact x
  · exact y
  exact h _

end Sketch
end BGT.Gap.Power.Rotations
