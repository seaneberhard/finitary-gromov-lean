/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.StableRadii
public import PowerGap.RotationNets
public import PowerGap.Labels

/-! Use the smaller of the ambient volume estimate and the word count for a window. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise
open Module
open scoped BigOperators RealInnerProductSpace
namespace Sketch

open ContinuousLinearMap InnerProductSpace Submodule
open scoped Classical ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {U V Y : Rot E} {M A B C J K : E →L[ℝ] E} {x y z : E}
 {P Q : Submodule ℝ E} {w h r : ℝ}

set_option exponentiation.threshold 90000000
variable {t e i j q z : ℕ} {big : 6000001 ≤ t} 
  {I : Type} [Finite I] {S : Finset I} {R : I → Rot E} [DecidableEq (Rot E)]
variable {D F : Finset (Rot E)}

variable {W X : Rot E} {b c : Finset (Rot E)}

omit [DecidableEq (Rot E)] in
theorem window_volume (big : 6000001 ≤ t) {k m : ℕ}
    (size : finrank ℝ E ≤ t^(e+1)) (charge : e+55 ≤ k+m)
    (h : Apart b (fixedR t)) : b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  classical
  have w := unit_family_cost (univ : Finset b) (fun Y => op Y.val)
    (fun _ _ => norm_op _) (t^39)
  rw [BGT.Walks.end_dim] at w
  have a : (univ : Finset b).card ≤ 2^((t^39+3)*(finrank ℝ E)^2) := by
    refine le_trans (card_le_cost ?_) w
    intro X _ Y _ ne
    exact (fixed_floor big (t^32) (by omega)).trans_lt
      ((h _ X.property _ Y.property (fun z => ne (Subtype.ext z))).trans_le
        (separation_le _ _))
  rw [card_univ,Fintype.card_coe] at a
  refine a.trans (Nat.pow_le_pow_right (by decide) ?_)
  have tp : 0 < t := by omega
  have p : t^39+3 ≤ t^40 := by
    have g := Nat.le_self_pow (by decide : (39:ℕ) ≠ 0) t
    have j := Nat.mul_le_mul_right (t^39) (show 2 ≤ t by omega)
    rw [pow_succ' t 39]
    omega
  rw [sq,Nat.mul_left_comm, Nat.mul_assoc (finrank ℝ E),← pow_add]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul p size).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right tp (by omega)

omit [DecidableEq (Rot E)] in
theorem local_window_cap (big : 6000001 ≤ t) {k m v : ℕ}
    (size : finrank ℝ E ≤ t^(e+1)) (low : t^e ≤ finrank ℝ E)
    (charge : min (2*e+55) (v+1) ≤ e+k+m)
    (h : Apart b (fixedR t)) (cap : b.card ≤ 2^(t^v)) :
    b.card ≤ 2^(finrank ℝ E*t^(k-1)*t^m) := by
  rw [min_le_iff] at charge
  rcases charge with a|a
  · exact window_volume big size (by omega) h
  refine cap.trans (Nat.pow_le_pow_right (by decide) ?_)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ low))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end Sketch
end BGT.Gap.Power.Rotations
