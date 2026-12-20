/- Lean proofs for the group growth gap, 19 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.DiscClean

/-! The inverse sample is used in the second order by conjugating the whole moment grid, without moving the projector. -/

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

def ordered (N : ℕ) (A B : MomentGrid) (z : ℂ) :=
  cleans N A B true z ∧ cleans N B A false z

theorem orders_cost (l : N ≤ 2^h) (p : ‖P‖ ≤ 1) (t : Thin (1-P) ε) (ep : 0 ≤ ε)
    (s : ScalarList J K) (x : ‖X‖ ≤ 1) (y : ‖Z‖ ≤ 1)
    (cx : Commute J X) (cy : Commute J Z) (c : Commute J (op U))
    (v : GoodTrace N η (screen P (units4 J K)) X Z U)
    (w : GoodTrace N η (screen P (units4 J K)) Z X U⁻¹) (e : η ≤ tol) :
    Charge N (144*arcDebit h N ε) (ordered N (momentsOf J X (spun Z U))
      (momentsOf J (spun Z U) X)) := by
  have j := scalar_skew (scalar_cases s).1
  have d := commute_adj c j
  rw [adj_op_inv] at d
  have a := clean_cost l p t ep s x (spun_small y U) cx (commute_spun c j cy) v e true
  have b := clean_cost l p t ep s y (spun_small x U⁻¹) cy (commute_spun d j cx) w e false
  rw [← moments_spin s c Z (spun X U⁻¹),← moments_spin s c (spun X U⁻¹) Z,spun_cancel] at b
  exact (a.and b).mono (le_of_eq (by ring)) (fun _ f => f)

end Disc

end Sketch
end BGT.Gap.Power.Rotations
