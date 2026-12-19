/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscFactors

/-! Simultaneous good-phase hypotheses for all screened terms in one order of the letters. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

namespace Disc

open scoped ComplexConjugate
variable {N L n m i j h d : ℕ} {z w : ℂ} {s ρ ε η : ℝ}

open ContinuousLinearMap InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X Y J K P A B S M D Z : E →L[ℝ] E} {U V W : Rot E}
  {R : Fin 4 → E →L[ℝ] E} {b : Bool}

def regular (N : ℕ) (P J K X Y : E →L[ℝ] E) (z : ℂ) : Prop :=
  ∀ l : Fin 4,
    (fixedTests z N P (units4 J K l) (fun i => (Y*X)^i) ∧
     fixedTests z N P (units4 J K l) (altWord X Y)) ∧
    ∀ w : Fin 4,
      (∀ m ≤ N, variedTests z N P (units4 J K l) (units4 J K w) X (altWord X Y) m) ∧
      (∀ m ≤ N, variedTests z N P (units4 J K l) (units4 J K w) X (fun i => (X*Y)^i) m)

theorem regular_cost (l : N ≤ 2^h) (u : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (e : 0 ≤ ε)
    (c : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) :
    Charge N (72*debit h N ε) (regular N P J K X Y) := by
  have r := units4_bound c
  have a := alt_small x y
  have b := pow_small (mul_small y x)
  have d := pow_small (mul_small x y)
  have z := four_charge (fun i =>
    ((left_cost l t e (r i) b).and (left_cost l t e (r i) a)).and
      (four_charge (fun j =>
        (right_cost l u t x (r i) (r j) a).and (right_cost l u t x (r i) (r j) d))))
  exact z.mono (le_of_eq (by ring)) fun _ v => v

end Disc

end Sketch
end BGT.Gap.Power.Rotations
