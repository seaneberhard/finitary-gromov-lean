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

end Disc

end Sketch
end BGT.Gap.Power.Rotations
