/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscArcCost
public import PowerGap.DiscRegular

/-! The radial first moment budget covers every screened test. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N n m i j h d b : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J K X Y T P A B S M D Z : E →L[ℝ] E} {x y : E}

theorem left_arc {F : ℕ → E →L[ℝ] E}
    (l : N ≤ 2^h) (t : Thin (1-P) ε) (e : 0 ≤ ε)
    (p : ‖S‖ ≤ 1) (f : progression F) :
    Charge N (arcDebit h N ε) (fun z => fixedTests z N P S F) := by
  have d : Thin (S-P*S) ε := by simpa only [sub_mul,one_mul] using t.right p
  have a : Thin (adjoint S - adjoint (P*S)) (2*ε) := by
    rw [← map_sub]
    exact fun Z u => (d.adj Z u).trans (by linarith)
  have b (i : ℕ) : leftTest S F i-leftTest (P*S) F i = tau ((adjoint S-adjoint (P*S))*F i) := by
    rw [sub_mul,map_sub]
    rfl
  simpa only [fixedTests,pow_zero,mul_one] using arc_cost l f a b 0

theorem right_arc {F : ℕ → E →L[ℝ] E}
    (l : N ≤ 2^h) (u : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (e : 0 ≤ ε) (x : ‖X‖ ≤ 1)
    (p : ‖S‖ ≤ 1) (q : ‖A‖ ≤ 1) (f : progression F) :
    Charge N (2*arcDebit h N ε) (fun z => ∀ m ≤ N, variedTests z N P S A X F m) := by
  have v := tol_pos
  refine row_charge (R := fun m z => variedTests z N P S A X F m)
    (c := arcDebit h N ε) (by unfold arcDebit firstRate; positivity) ?_ _
  intro m
  have d : Thin (adjoint A*X^(m+1)*S-adjoint (P*A)*X^(m+1)*(P*S)) (2*ε) := by
    intro D h
    rw [tau_comm,sub_mul,map_sub,two_mul]
    exact two_trace_change u t p q h (pow_small x _)
  unfold variedTests
  refine arc_cost l f d ?_ m
  intro i
  rw [sub_mul,map_sub]
  rfl

theorem regular_arc (l : N ≤ 2^h) (u : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (e : 0 ≤ ε)
    (c : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    Charge N (72*arcDebit h N ε) (regular N P J K X Y) := by
  have r := units4_bound c
  have a := alt_power_series x y
  have b := pure_power (mul_small y x)
  have d := pure_power (mul_small x y)
  have z := four_charge (fun i =>
    ((left_arc l t e (r i) b).and (left_arc l t e (r i) a)).and
      (four_charge (fun j =>
        (right_arc l u t e x (r i) (r j) a).and (right_arc l u t e x (r i) (r j) d))))
  exact z.mono (le_of_eq (by ring)) fun _ v => v
end Disc

end Sketch
end BGT.Gap.Power.Rotations
