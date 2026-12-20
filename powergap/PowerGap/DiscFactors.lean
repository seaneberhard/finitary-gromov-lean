/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscDebit
public import PowerGap.ScreenPair

/-! A pair of single-trace factors. Only the second one depends on the row index. -/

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

def leftTest (S : E →L[ℝ] E) (M : ℕ → E →L[ℝ] E) (i : ℕ) : ℝ :=
  tau (adjoint S*M i)

def rightTest (S A B : E →L[ℝ] E) (D : ℕ → E →L[ℝ] E) (i : ℕ) : ℝ :=
  tau (adjoint A*B*S*D i)

def fixedTests (z : ℂ) (N : ℕ) (P S : E →L[ℝ] E) (M : ℕ → E →L[ℝ] E) :=
  ‖realPoly N (leftTest S M) z-realPoly N (leftTest (P*S) M) z‖ ≤ tol

def variedTests (z : ℂ) (N : ℕ) (P S A X : E →L[ℝ] E) (D : ℕ → E →L[ℝ] E) (m : ℕ) :=
  ‖realPoly N (rightTest S A (X^(m+1)) D) z -
    realPoly N (rightTest (P*S) (P*A) (X^(m+1)) D) z‖ ≤ tol*2^m

end Disc

end Sketch
end BGT.Gap.Power.Rotations
