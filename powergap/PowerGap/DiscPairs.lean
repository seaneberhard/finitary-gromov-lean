/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscGrid
public import PowerGap.DiscRegular

/-! Perturb two factors after summing each radial polynomial. This avoids paying one exceptional rank per moment. -/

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

theorem pair_bound {a b c d : ℂ}
    (x : ‖a‖ ≤ 8) (y : ‖b‖ ≤ 8*2^m) (v : ‖a-c‖ ≤ tol) (w : ‖b-d‖ ≤ tol*2^m) :
    ‖a*b-c*d‖ ≤ 20*tol*2^m := by
  have h := (norm_sub_le a (a-c)).trans (add_le_add x v)
  rw [sub_sub_cancel] at h
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have p := tol_pos
  refine (add_le_add (mul_le_mul v y (norm_nonneg _) p.le)
    (mul_le_mul h w (norm_nonneg _) (by positivity))).trans ?_
  unfold tol
  linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m]

def paired (N : ℕ) (S A X : E →L[ℝ] E) (m : ℕ) (F G : ℕ → E →L[ℝ] E) (z : ℂ) :=
  realPoly N (leftTest S F) z * (z*realPoly N (rightTest S A (X^(m+1)) G) z)

theorem pairing {F G : ℕ → E →L[ℝ] E} (u : ‖z‖ ≤ 1)
    (a : ‖realPoly N (leftTest S F) z‖ ≤ 8)
    (b : ‖z*realPoly N (rightTest S A (X^(m+1)) G) z‖ ≤ 8*2^m)
    (v : fixedTests z N P S F) (w : variedTests z N P S A X G m) :
    ‖paired N S A X m F G z - paired N (P*S) (P*A) X m F G z‖ ≤ 20*tol*2^m := by
  refine pair_bound a b v ?_
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) u).trans w

def tested (N : ℕ) (S A X Y : E →L[ℝ] E) (m : ℕ) (z : ℂ) :=
  grid N (fun i j => (loopTerm S (adjoint A*X^(m+1)) X Y i j:ℂ)) z

theorem tested_eq (N : ℕ) (S A X Y : E →L[ℝ] E) (m : ℕ) (z : ℂ) :
    tested N S A X Y m z =
      paired N S A X m (fun i => (Y*X)^i) (altWord X Y) z -
      paired N S A X m (altWord X Y) (fun j => (X*Y)^j) z := by
  unfold tested paired realPoly
  rw [← grid_pair,← grid_pair,← grid_sub]
  simp only [loopTerm,rightTest,leftTest,Complex.ofReal_sub,Complex.ofReal_mul]

end Disc

end Sketch
end BGT.Gap.Power.Rotations
