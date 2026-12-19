/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.GramMean

/-! Orthogonal sign columns indexed by binary characters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open scoped Classical

variable {I D M L : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype M] [Fintype L] [DecidableEq L]

def walsh (f x : L → Bool) : ℝ := ∏ i, if f i then signAt x i else 1

omit [DecidableEq L] in
theorem walsh_abs (f x : L → Bool) : |walsh f x| = 1 := by
  unfold walsh
  rw [abs_prod]
  apply prod_eq_one
  intro i _
  simp only [signAt]
  split_ifs <;> norm_num

theorem walsh_mean (f g : L → Bool) :
    (univ.expect fun x : L → Bool => walsh f x * walsh g x) = diag f g := by
  by_cases h : f = g
  · subst g
    have m (x) : walsh f x * walsh f x = 1 := by
      rw [← sq,← sq_abs,walsh_abs,one_pow]
    simp [m]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let z := fun (j : L) (b : Bool) =>
    (if f j then (if b then (1:ℝ) else -1) else 1) *
    (if g j then (if b then (1:ℝ) else -1) else 1)
  have zi : univ.expect (z i) = 0 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    cases u : f i <;> cases w : g i <;> simp [u,w] at hi ⊢
  rw [diag,ite_eq_right h]
  simp only [walsh,← prod_mul_distrib]
  exact (mean_prod z).trans (prod_eq_zero (mem_univ i) zi)

omit [DecidableEq L] in
theorem walsh_bit (f x : L → Bool) (v : Bool) :
    (if decide (0 < (if v then (1:ℝ) else -1) * walsh f x) then (1:ℝ) else -1) =
      (if v then (1:ℝ) else -1) * walsh f x := by
  have w := walsh_abs f x
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp w with h|h <;> cases v <;> norm_num [h]

end Sketch
end BGT.Gap.Power.Rotations
