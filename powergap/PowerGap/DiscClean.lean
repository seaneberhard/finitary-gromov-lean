/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscArcTest
public import PowerGap.DiscTravel
public import PowerGap.DiscDifference

/-! On a regular phase the loop equation for the original traces is accurate enough to close the bootstrap. -/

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

variable {l w₀ : Fin 4}

def cleans (N : ℕ) (A B : MomentGrid) (b : Bool) (z : ℂ) :=
  (N:ℝ)^2*‖z‖^N ≤ tol → Clean N A B b z

theorem regular_clean (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖spun Z U‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J (spun Z U)) (p : ‖P‖ ≤ 1)
    (v : GoodTrace N η (screen P (units4 J K)) X Z U) (e : η ≤ tol)
    (g : regular N P J K X (spun Z U) z) :
    cleans N (momentsOf J X (spun Z U)) (momentsOf J (spun Z U) X) b z := by
  intro d u _ a r m k
  have f : ∀ i, ‖screen P (units4 J K) i‖ ≤ 1 := fun i => mul_small p (units4_bound s i)
  have t (w : Fin 4) (l : w = 0 ∨ w = 1) :
      ‖testedRow N (units4 J K) X (spun Z U) m w z‖ ≤ 169*tol*2^m := by
    refine (norm_le_norm_sub_add _ (testedRow N (screen P (units4 J K)) X (spun Z U) m w z)).trans ?_
    exact (add_le_add (regular_difference s x y cx cy k u a r g l)
      (screened_grid f x y v e u d k.le w)).trans_eq (by ring)
  rw [residual_complex s cx cy]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  refine (add_le_add (t 0 (Or.inl rfl)) (t 1 (Or.inr rfl))).trans ?_
  unfold tol
  linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) m]

theorem clean_cost (l : N ≤ 2^h) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖spun Z U‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J (spun Z U))
    (v : GoodTrace N η (screen P (units4 J K)) X Z U) (e : η ≤ tol) (b : Bool) :
    Charge N (72*arcDebit h N ε) (cleans N (momentsOf J X (spun Z U))
      (momentsOf J (spun Z U) X) b) :=
  (regular_arc l p t ep s x y).mono le_rfl (fun _ => regular_clean s x y cx cy p v e)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
