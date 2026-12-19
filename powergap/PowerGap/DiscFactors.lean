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

theorem left_cost {F : ℕ → E →L[ℝ] E}
    (l : N ≤ 2^h) (t : Thin (1-P) ε) (e : 0 ≤ ε)
    (p : ‖S‖ ≤ 1) (f : ∀ i, ‖F i‖ ≤ 1) :
    Charge N (debit h N ε) (fun z => fixedTests z N P S F) := by
  apply unweighted l
  intro i _
  have d : Thin (S-P*S) ε := by simpa only [sub_mul,one_mul] using t.right p
  rw [leftTest,leftTest,← map_sub,← sub_mul,← map_sub,tau_comm]
  exact (d.adj _ (f i)).trans (by linarith)

theorem right_cost {F : ℕ → E →L[ℝ] E}
    (l : N ≤ 2^h) (u : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (x : ‖X‖ ≤ 1)
    (p : ‖S‖ ≤ 1) (q : ‖A‖ ≤ 1) (f : ∀ i, ‖F i‖ ≤ 1) :
    Charge N (2*debit h N ε) (fun z => ∀ m ≤ N, variedTests z N P S A X F m) := by
  refine row_charge (R := fun m z => variedTests z N P S A X F m) (debit_nonneg _ _ _) ?_ _
  intro m
  apply weighted l
  intro i _
  rw [two_mul]
  exact two_trace_change u t p q (f i) (pow_small x _)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
