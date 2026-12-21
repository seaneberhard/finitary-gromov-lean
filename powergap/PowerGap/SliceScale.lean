/- Lean proofs for the group growth gap, 20 December 2026.
Apache-2.0. See LICENSE and the source credits in the accompanying README. -/
module
public import PowerGap.SliceConflict

/-! The two errors and the product separation fit simultaneously at relative precision. -/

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

variable {b x y δ ζ : ℝ}

theorem slice_precision (hp : 0 ≤ h) (lo : 32 ≤ b) (limit : h*b^4 ≤ 1) (x : ℝ) :
    18*h*(26*x)^2 ≤ x^2/b := by
  have pb : 0 < b := by linarith only [lo]
  have i : (12168:ℝ) ≤ b^3 := (by norm_num : (12168:ℝ) ≤ 32^3).trans
    (pow_le_pow_left₀ (by norm_num) lo 3)
  rw [le_div_iff₀ pb]
  calc
    _ = (h*b*x^2)*12168 := by ring
    _ ≤ (h*b*x^2)*b^3 := mul_le_mul_of_nonneg_left i (by positivity)
    _ = h*b^4*x^2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) limit

theorem slice_digit_room (hp : 0 ≤ h) (lo : 32 ≤ b) (limit : h*b^4 ≤ 1)
    (y₀ : 0 ≤ y) (cost : y ≤ b) (tiny : 2*δ*b^2 ≤ x^2) :
    δ+2*(y*(4*h*(26*x)))^2 ≤ x^2/b^2 := by
  have pb : 0 < b := by linarith only [lo]
  have i : (208:ℝ) ≤ b^2 := (by norm_num : (208:ℝ) ≤ 32^2).trans
    (pow_le_pow_left₀ (by norm_num) lo 2)
  have l : 208*y*h*b ≤ 1 := by
    refine le_trans ?_ limit
    have k := mul_le_mul_of_nonneg_right (mul_le_mul i cost y₀ (sq_nonneg _))
      (show 0 ≤ h*b by positivity)
    convert k using 1 <;> ring
  have m := mul_le_of_le_one_left (sq_nonneg x)
    ((pow_le_pow_left₀ (by positivity) l 2).trans_eq (one_pow 2))
  rw [le_div_iff₀ (by positivity : 0 < b^2)]
  linarith only [m,tiny]

theorem slice_entry_cost {d : ℝ} (p : 0 ≤ d) (lo : 0 < b) (dim : 4*d ≤ b^2) (x : ℝ) :
    √d*(2*(x^2/b^2)) ≤ x^2/b := by
  have a : √d*2 ≤ b := le_of_sq_le_sq (by
    rw [mul_pow,Real.sq_sqrt p]; linarith only [dim]) lo.le
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ x^2/b^2)).trans_eq ?_
  field_simp

end Sketch
end BGT.Gap.Power.Rotations
