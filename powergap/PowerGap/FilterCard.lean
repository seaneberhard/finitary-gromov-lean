/- Lean proofs for the group growth gap, 18 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.FilterExpense

/-! Bound the size of a finite family after removing resonant pairs with a polynomial. -/

@[expose] public noncomputable section
namespace BGT.Gap.Power.Rotations
open Finset Filter Real
open scoped Pointwise

open Module

open scoped BigOperators RealInnerProductSpace
namespace Sketch

set_option exponentiation.threshold 25000000
variable {t d e n j i k m l r M L H a : ℕ}

theorem filter_price (big : 6000001 ≤ t) (dp : 0 < d) (dim : d ≤ t^3000001)
    (size : e ≤ d*t^l) (deg : M ≤ d*t^m) (room : 2+m ≤ j) (cap : j ≤ l) (hi : l ≤ 3000001) :
    2*filterRank d e (d*t^j) M ≤ 2^(d*t^(j+4)) := by
  have tp : 0 < t := by omega
  have a := angular_rectangle_cost big (by decide : 0 ≤ 6000002) (cap.trans hi) dim dp
    (size.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right tp hi)))
  have w : 2 ≤ 4*t^0 := by simp
  rw [filterRank,← Nat.mul_assoc]
  refine (Nat.mul_le_mul ((Nat.mul_le_mul_right _ w).trans a)
    (sieve_price_bound big dim deg room)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_add,show j+4 = j+3+1 by omega,pow_succ' t (j+3)]
  apply Nat.mul_le_mul_left
  have v := Nat.pow_le_pow_right tp (by omega : j ≤ j+3)
  exact (show t^(j+3)+t^j ≤ 2*t^(j+3) by omega).trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ t))

variable {I E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Finset ℕ} {Q h : ℕ}

theorem filter_card (big : 6000001 ≤ t) (dp : 0 < finrank ℝ E)
    (dim : finrank ℝ E ≤ t^3000001) (size : finrank ℝ F ≤ finrank ℝ E*t^l)
    (room : 2+m ≤ j) (cap : j ≤ l) (hi : l ≤ 3000001) (angle : l < j+(i+i))
    (S : Finset I) (f : I → Rot E) (v : I → F) (unit : ∀ i ∈ S, ‖v i‖ = 1)
    (pos : ∀ j ∈ P, 0 < j) (top : ∀ j ∈ P, j ≤ Q) (lim : h ≤ finrank ℝ E)
    (deg : Q*finrank ℝ E*h*P.card ≤ finrank ℝ E*t^m)
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |⟪v x,v y⟫| ≤ invPower t (i+1) ∨
       ∃ q ∈ P, |angleFilter h q ((f x)⁻¹*f y)| ≤ invPower t (i+1)^(finrank ℝ E*t^j)) :
    S.card ≤ 2^(finrank ℝ E*t^(j+4)) := by
  have a := filter_small big dp dim size le_rfl room cap angle
  have b := filter_code (fun x : S => f x) (fun x => v x)
    (fun x => unit x x.property) pos top lim deg
    (fun x y e => pair x x.property y y.property (fun l => e (Subtype.ext l))) a
  rw [Fintype.card_coe] at b
  exact b.trans (filter_price big dp dim size le_rfl room cap hi)

end Sketch
end BGT.Gap.Power.Rotations
